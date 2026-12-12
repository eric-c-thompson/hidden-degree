"""Run the extension and its audits under one Windows job, with a RAM safeguard.
Only descendants launched by this process enter the job. No system process enumeration.
"""
from pathlib import Path
import ctypes as C, subprocess, sys, time, os
from datetime import datetime, timezone
if sys.platform != "win32":
    raise SystemExit("On other platforms use python scripts/verify.py.")
root=Path(__file__).resolve().parents[1]
w=root/".work"
w.mkdir(exist_ok=True)
k=C.WinDLL("kernel32",use_last_error=True)
def fn(name,res,*args):
    f=getattr(k,name)
    f.restype=res
    f.argtypes=args
    return f
ptr=C.c_void_p
dword=C.c_ulong
create=fn("CreateJobObjectW",ptr,ptr,ptr)
assign=fn("AssignProcessToJobObject",C.c_int,ptr,ptr)
query=fn("QueryInformationJobObject",C.c_int,ptr,dword,ptr,dword,ptr)
stop=fn("TerminateJobObject",C.c_int,ptr,dword)
memstat=fn("GlobalMemoryStatusEx",C.c_int,ptr)
openproc=fn("OpenProcess",ptr,dword,C.c_int,dword)
close=fn("CloseHandle",C.c_int,ptr)
set_working_set=fn("SetProcessWorkingSetSizeEx",C.c_int,ptr,C.c_size_t,C.c_size_t,dword)

def reserve_headroom(pid, available, resident, previous_limit=None):
    # Limit this job's compiler residency if the host is already busy.
    # Retain physical headroom. Kernel checking and private-commit limits are independent.
    target=max(192*2**20, min(3*2**30, resident+available-1408*2**20))
    if previous_limit is not None and abs(target-previous_limit)<128*2**20:
        return previous_limit
    handle=openproc(0x100|0x1000,0,pid)
    if not handle:
        raise C.WinError(C.get_last_error())
    try:
        if not set_working_set(handle, 4*2**20, target, 0x4):
            raise C.WinError(C.get_last_error())
        print(f"Compiler {pid} working-set limit {target/2**20:.0f} MiB",flush=True)
    finally:
        close(handle)
    return target
image=fn("QueryFullProcessImageNameW",C.c_int,ptr,dword,ptr,ptr)
class BasicLimits(C.Structure):
    _fields_=[("process_time",C.c_longlong),("job_time",C.c_longlong),
              ("flags",dword),("min_working_set",C.c_size_t),("max_working_set",C.c_size_t),
              ("active_process_limit",dword),("affinity",C.c_size_t),("priority",dword),
              ("scheduling",dword)]

class ExtendedLimits(C.Structure):
    _fields_=[("basic",BasicLimits),("io_counters",C.c_ulonglong*6),
              ("process_memory",C.c_size_t),("job_memory",C.c_size_t),
              ("peak_process_memory",C.c_size_t),("peak_job_memory",C.c_size_t)]

set_job_info=fn("SetInformationJobObject",C.c_int,ptr,dword,ptr,dword)

class Counters(C.Structure):
    _fields_=[("cb",dword),("faults",dword)]+[(n,C.c_size_t) for n in (
        "peak_rss","rss","peak_pp","pp","peak_np","np","pagefile","peak_commit")]
get=C.WinDLL("psapi").GetProcessMemoryInfo
get.argtypes=[ptr,ptr,dword]
def free():
    buff=C.create_string_buffer(64)
    dword.from_buffer(buff).value=64
    if not memstat(buff):raise C.WinError(C.get_last_error())
    return C.c_ulonglong.from_buffer(buff,16).value
class Pids(C.Structure):
    _fields_=[("assigned",dword),("count",dword),("ids",C.c_size_t*256)]
def lean_children(job):
    a=Pids()
    if not query(job,3,C.byref(a),C.sizeof(a),None):
        raise C.WinError(C.get_last_error())
    for pid in a.ids[:a.count]:
        h=openproc(0x1000|0x10,0,pid)
        if not h: continue
        try:
            buf=C.create_unicode_buffer(32768)
            size=dword(32768)
            if image(h,0,buf,C.byref(size)) and Path(buf.value).name.lower()=="lean.exe":
                c=Counters()
                c.cb=C.sizeof(c)
                if get(h,C.byref(c),c.cb):
                    yield pid,c
        finally:
            close(h)
def label():
    for key in ["kernel-replay","axioms","incremental-build","build"]:
        path=root/"logs"/(key+".txt")
        if path.exists() and path.stat().st_mtime>=since-0.1:
            if key not in ("incremental-build","build"):return key
            with path.open("rb") as stream:
                stream.seek(max(0,path.stat().st_size-4000))
                lines=stream.read().decode("utf8","replace").splitlines()
            hits=[l for l in lines if l.startswith("$ lake") and "+HiddenDegree" in l]
            return hits[-1].split("+")[-1].split(":")[0] if hits else key
    return "startup"
def now():
    return datetime.now(timezone.utc).isoformat()
def launch(args,log):
    global since
    since=time.time()
    job=create(None,None)
    if not job:raise C.WinError(C.get_last_error())
    limits=ExtendedLimits()
    limits.basic.flags=0x2000  # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    if not set_job_info(job,9,C.byref(limits),C.sizeof(limits)):
        error=C.WinError(C.get_last_error())
        close(job)
        raise error
    gate=w/("go-"+str(os.getpid())+".token")
    env=dict(os.environ,LEAN_NUM_THREADS="1",PYTHONUTF8="1",PYTHONIOENCODING="utf-8",HD_GUARDED_CHILD="1")
    script="import time,sys,subprocess,pathlib\nwhile not pathlib.Path(sys.argv[1]).exists(): time.sleep(.1)\nsys.exit(subprocess.call(sys.argv[2:]))"
    p=subprocess.Popen([sys.executable,"-c",script,str(gate),*args],cwd=root,env=env)
    if not assign(job,int(p._handle)):
        code=C.get_last_error();p.terminate();p.wait();raise C.WinError(code)
    gate.touch(exist_ok=False)
    current={}
    residency={}
    next_sample=time.monotonic()
    low_since=None
    if not log.exists():
        log.write_text("start_utc\tend_utc\tstage\tpid\tpeak_working_set_bytes\tpeak_commit_bytes\tminimum_available_system_bytes\tstatus\n",encoding="utf8")
    def finish(pid,reason):
        start,name,peak,commit,low=current.pop(pid)
        residency.pop(pid,None)
        with log.open("a",encoding="utf8") as f:
            f.write(f"{start}\t{now()}\t{name}\t{pid}\t{peak}\t{commit}\t{low}\t{reason}\n")
        print(f"{name} ({pid}) {reason}, peak working set {peak/2**30:.2f} GiB, min available {low/2**30:.2f} GiB",flush=True)
    try:
        while p.poll() is None:
            avail=free()
            alive=set()
            instantaneous={}
            for pid,m in lean_children(job):
                alive.add(pid)
                instantaneous[pid]=(m.rss,m.pagefile,m.faults)
                if pid not in current:
                    residency[pid]=reserve_headroom(pid,avail,m.rss)
                    current[pid]=[now(),label(),0,0,avail]
                elif time.monotonic() >= next_sample or avail<896*2**20:
                    residency[pid]=reserve_headroom(pid,avail,m.rss,residency[pid])
                rec=current[pid]
                rec[2]=max(rec[2],m.peak_rss)
                rec[3]=max(rec[3],m.peak_commit)
                rec[4]=min(rec[4],avail)
            for pid in set(current)-alive:finish(pid,"ended")
            if alive and avail<640*2**20:
                if low_since is None:
                    low_since=time.monotonic()
                    for pid in alive:
                        # Discard this compiler's cold resident pages first. Windows
                        # reloads them on demand. Proof checking continues normally.
                        handle=openproc(0x0100|0x0400,0,pid)
                        if handle:
                            try:
                                trim=C.WinDLL("psapi").EmptyWorkingSet
                                trim.argtypes=[ptr]
                                if trim(handle):
                                    print(f"Trimmed compiler {pid} for physical headroom.",flush=True)
                            finally:
                                close(handle)
            else:
                low_since=None
            pressure=alive and (avail<320*2**20 or
                (low_since is not None and time.monotonic()-low_since>=8))
            if len(alive)>1 or pressure or any(v[3]>4*1024**3 for v in current.values()):
                print(f"Guard stopped verification: {len(alive)} active compiler processes, "
                      f"{avail/2**20:.0f} MiB system availability, "
                      f"{max((v[3] for v in current.values()), default=0)/2**20:.0f} MiB peak compiler commit.",
                      flush=True)
                stop(job,99)
                for pid in list(current):finish(pid,"guard")
                p.wait()
                return 99
            if alive and time.monotonic() >= next_sample:
                timestamp=now()
                with log.with_suffix(".live").open("w",encoding="utf8") as sample:
                    for pid in sorted(alive):
                        _, stage, rss, commit, _=current[pid]
                        now_rss,now_commit,faults=instantaneous[pid]
                        sample.write(f"{timestamp} {stage} pid={pid} peak_rss={rss} peak_commit={commit} available={avail} "
                                     f"current_rss={now_rss} current_commit={now_commit} page_faults={faults}\n")
                next_sample=time.monotonic()+15
            time.sleep(.25)
        for pid in list(current):finish(pid,"ended")
        return p.returncode
    finally:
        if p.poll() is None:stop(job,98);p.wait()
        close(job)
        gate.unlink(missing_ok=True)
if __name__=="__main__":
    logs=root/"logs"
    logs.mkdir(exist_ok=True)
    code=launch([sys.executable,"-u",str(root/"scripts"/"verify.py"),*sys.argv[1:]],
                logs/"windows-memory.tsv")
    raise SystemExit(code)
