"""Independently replay small object blocks, with exact duplicate-theorem checks.

Run with the pinned Lake toolchain. This driver takes a build SHA manifest,
checks every project source and object before/after replay, and records all Lean
commands and their exit codes.
"""
import argparse,collections,hashlib,json,os,subprocess,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"scripts"))
from serial_build import build_order
from baseline import digest

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("manifest",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--size-mib",type=int,default=180)
    ap.add_argument("--modules",type=int,default=40)
    ap.add_argument("--resume", action="store_true",
                    help="Reuse only matching successful subprocess records from an interrupted run.")
    ap.add_argument("--target",default="HiddenDegree",help="Replay exactly this local dependency closure.")
    args=ap.parse_args()
    if min(args.modules,args.size_mib)<1:ap.error("block limits must be positive")
    root=args.root.resolve()
    report=args.output.resolve()
    if args.resume:
        if not report.is_dir() or (report/"summary.txt").exists():
            raise ValueError("expected an interrupted replay")
    else:
        report.mkdir(parents=True,exist_ok=False)
    checker=Path(__file__).with_name("ReplayShard.lean")
    manifest=args.manifest.read_bytes()
    pins=dict((p,sha) for sha,p in (line.split("  ",1) for line in manifest.decode("utf8").splitlines()))
    full_order=build_order(root)
    def file(m,suffix,base=""):
        return (Path(base)/Path(*m.split("."))).with_suffix(suffix).as_posix()
    def obj(m):return file(m,".olean",".lake/build/lib/lean")
    if args.target not in full_order:raise ValueError("unknown target")
    # Require exact agreement between the published source/object manifest,
    # the selected source closure and the direct imports read from each object.
    import re
    deps={}
    for m in full_order:
        body=(root/file(m,".lean")).read_text(encoding="utf8")
        deps[m]=set(re.findall(r"^\s*(?:public\s+)?import\s+(HiddenDegree(?:\.\w+)+)\s*(?:--[^\n]*)?$",body,re.M))
    needed=set()
    def include(name):
        if name in needed:return
        needed.add(name)
        for n in deps[name]:include(n)
    include(args.target)
    order=[m for m in full_order if m in needed]
    src_pins={p for p in pins if p.startswith("HiddenDegree/") and p.endswith(".lean") or p=="HiddenDegree.lean"}
    obj_pins={p for p in pins if p.startswith(".lake/build/lib/lean/HiddenDegree") and p.endswith(".olean")}
    if src_pins!={file(m,".lean") for m in needed} or obj_pins!={obj(m) for m in needed}:
        raise ValueError("module pins differ from requested closure")
    if args.target=="HiddenDegree" and order!=full_order:
        raise ValueError("missing project modules")
    def verify_files():
        for m in order:
            for p in [file(m,".lean"),obj(m)]:
                if pins.get(p)!=digest(root/p):raise ValueError("unmatched build identity "+p)
    verify_files()
    dependencies=[file(m,".lean") for m in order]+[obj(m) for m in order]
    scripts=[checker,Path(__file__),root/"scripts"/"serial_build.py",root/"scripts"/"baseline.py"]
    pins_files=[root/name for name in ["lean-toolchain","lakefile.toml","lake-manifest.json"]]
    identities={path:digest(path) for path in scripts+pins_files}
    def fixed(path,data):
        if path.exists():
            if not args.resume or path.read_text(encoding="utf8")!=data:
                raise ValueError("replay checkpoint mismatch: "+path.name)
        else:
            path.write_text(data,encoding="utf8")
    fixed(report/"inputs.sha256","".join(f"{pins[p]}  {p}\n" for p in dependencies)+
          "".join(f"{h}  {p.name}\n" for p,h in identities.items()))
    fixed(report/"build-manifest.sha256",hashlib.sha256(manifest).hexdigest()+"\n")
    fixed(report/"scope.txt",f"{args.target}\n{args.modules} modules\n{args.size_mib} MiB\n")
    def lines(name,xs):
        p=report/(name+".txt")
        fixed(p,"\n".join(xs)+"\n")
        return str(p)
    def run(name,*arguments):
        log=report/(name+".log")
        cmd=["lake","env","lean","-j1","--run",str(checker),*arguments]
        tag=report/(name+".sha256")
        command="$ "+subprocess.list2cmdline(cmd)
        if args.resume and tag.exists():
            if tag.read_text(encoding="utf8").strip()!=digest(log):
                raise ValueError("modified earlier subprocess log "+name)
            print("Authenticated",name,flush=True)
        else:
            if log.exists():
                # Preserve the interrupted attempt before retrying this chunk.
                index=1
                while (report/f"{name}.attempt-{index}.log").exists():
                    index+=1
                log.rename(report/f"{name}.attempt-{index}.log")
            with log.open("xb") as stream:
                stream.write((command+"\n").encode());stream.flush()
                status=subprocess.run(cmd,cwd=root,env=dict(os.environ,LEAN_NUM_THREADS="1"),stdout=stream,stderr=subprocess.STDOUT)
                stream.write(f"\nexit code {status.returncode}\n".encode())
            if status.returncode:raise RuntimeError("See "+str(log))
            tag.write_text(digest(log)+"\n",encoding="utf8")
            print("Accepted",name,flush=True)
        record=log.read_text(encoding="utf8").splitlines()
        if record[0]!=command or record[-1]!="exit code 0":
            raise ValueError("wrong subprocess or status "+name)
        return [json.loads(line.removeprefix("REPLAY ")) for line in record if line.startswith("REPLAY ")]
    blocks=[];pending=[];size=0
    for m in order:
        n=(root/obj(m)).stat().st_size
        if pending and (len(pending)>=args.modules or size+n>args.size_mib*2**20):
            blocks.append(pending);pending=[];size=0
        pending.append(m);size+=n
    if pending:blocks.append(pending)
    headers={};external=set();seen=set()
    for j,ms in enumerate(blocks):
        rec=run(f"headers-{j}","imports",lines(f"block-{j}",ms))
        if [row.get("module") for row in rec]!=ms:raise ValueError("missing header")
        for row in rec:
            m=row["module"]
            if row["event"]!="header" or m in seen:raise ValueError(m)
            local_imports={dep for dep in row["imports"] if dep=="HiddenDegree" or dep.startswith("HiddenDegree.")}
            if local_imports!=deps[m]:raise ValueError("source/object import mismatch for "+m)
            for dep in row["imports"]:
                if dep=="HiddenDegree" or dep.startswith("HiddenDegree."):
                    if dep not in seen:raise ValueError(f"{m} requires unverified or unordered {dep}")
                else:external.add(dep)
            headers[m]=row;seen.add(m)
    extfile=lines("external",sorted(external))
    previous=[];names={};duplicates=[];external_copies=0
    total=collections.Counter();allowed={"propext","Classical.choice","Quot.sound"}
    for j,ms in enumerate(blocks):
        rec=run(f"replay-{j}","shard",str(report/f"block-{j}.txt"),lines(f"prior-{j}",previous),extfile)
        local=collections.defaultdict(dict)
        complete=[]
        for e in rec:
            kind=e["event"];m=e["module"]
            if kind=="import":
                if m not in previous:raise ValueError(m)
                continue
            if m not in ms:raise ValueError(m)
            if kind=="declaration":
                pos=e["position"];n=e["name"]
                if not 0<=pos<headers[m]["total"] or pos in local[m]:raise ValueError(e)
                local[m][pos]=n
                if n in names:duplicates.append((n,*names[n],m,pos))
                else:
                    names[n]=(m,pos)
                    external_copies+=int(e["copy"])
            elif kind=="module":
                h=headers[m]
                if e["checked"]!=len(local[m]) or e["checked"]!=h["logical"] or e["skipped"]+e["checked"]!=h["total"]:raise ValueError(e)
                if not set(e["axioms"])<=allowed:raise ValueError(e)
                total.update(e["axioms"]);complete.append(m)
            else:raise ValueError(e)
        if complete!=ms:raise ValueError("incomplete block "+str(j))
        previous.extend(ms)
    for j,(name,m,a,n,b) in enumerate(duplicates):
        result=run(f"copy-{j}","compare",m,str(a),n,str(b))
        if result!=[dict(event="copy",name=name,first=m,second=n)]:raise ValueError(result)
    verify_files()
    if any(digest(p)!=h for p,h in identities.items()):
        raise ValueError("verification scripts or pinned Lake configuration changed")
    if args.manifest.read_bytes()!=manifest:raise ValueError("changed build manifest")
    if not names or previous!=order:raise ValueError("incomplete replay")
    msg=f"Kernel replay accepted {len(names)} distinct project constants and {len(duplicates)+external_copies} additional generated theorem copies in {len(blocks)} ordered blocks covering {len(previous)} modules. Transitive axioms: {sorted(total)}."
    (report/"summary.txt").write_text(msg+"\nexit code 0\n",encoding="utf8")
    print(msg,flush=True)
if __name__=="__main__":main()
