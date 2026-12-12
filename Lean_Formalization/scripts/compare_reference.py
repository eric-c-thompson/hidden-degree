"""Check the literal correspondence of supplementary outputs, independently of proof status."""
from baseline import digest as path_digest
import argparse
from pathlib import Path
import csv,io,zipfile,hashlib,re
root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("archive", type=Path, help="The original Computational_Certificates.zip")
zpath = parser.parse_args().archive
if not __debug__:
    raise SystemExit("Run without Python's -O option so every comparison is active.")
if path_digest(zpath) != "1733318b036eb6b3195f4d1b3f203140e964998d1c9a21882d50ba9255647e16":
    raise ValueError("reference archive SHA-256 does not match the supplied edition")
with zipfile.ZipFile(zpath) as archive:
    expected={n.split("/")[-1]:archive.read(n) for n in archive.namelist() if n.startswith("expected/") and not n.endswith("/")}
def lines(n):return expected[n].decode("utf8").splitlines()
def source(m):return (root/"HiddenDegree"/(m+".lean")).read_text(encoding="utf8")
def rows(n):
    return [tuple(map(int,r)) for r in list(csv.reader(lines(n)))[1:]]
def ints(s):return tuple(map(int,re.findall(r"\d+",s)))
records=[]
def add(n,k,m,decl,data,description):
    s=source(m)
    hit=re.search(r"^(?:private )?(?:def|theorem|lemma) "+re.escape(decl)+r"\b",s,re.M)
    if not hit:raise ValueError((m,decl))
    line=s.count("\n",0,hit.start())+1
    records.append([n,k,description," ".join(map(str,data)),"HiddenDegree/"+m+".lean",line,decl])
caps=rows("enumeration.csv")
assert [r[0] for r in caps]==list(range(1,27))
for k,r in enumerate(caps,2):
    m="CensusSmall" if r[0]<=18 else "CensusMedium" if r[0]<=24 else "CensusLarge"
    decl="row_"+str(r[0])
    match=re.search(r"^theorem "+decl+r" : CsvRow ([\d ]+) :=",source(m),re.M)
    assert ints(match[1])==r
    add("enumeration.csv",k,m,decl,r,"cap, exact odd, exact even, even without one, number without one, cumulative D")
cuts=rows("cut_extrema.csv")
assert [r[0] for r in cuts]==list(range(1,23))
for k,r in enumerate(cuts,2):
    decl="row_"+str(r[0])
    line=re.search(r"^def "+decl+r" : Row := (.+)$",source("CutTableWitnesses"),re.M)[1]
    match=re.fullmatch(r"⟨(\d+),(\d+),(\d+),\d+,⟨(\d+),.*?⟩,⟨(\d+),.*⟩⟩",line)
    assert tuple(map(int,match.groups()))==r
    add("cut_extrema.csv",k,"CutTableWitnesses",decl,r,"radius, total, peak, total witness mask, peak witness mask")
ind=lines("independent.txt")
assert len(ind)==28
for k,m in [(1,"CapTwentyFive"),(2,"CapTwentySixCounts")]:
    hit=re.search(r"theorem spectrum_count : \(paritySpectra (\d+) (\d+)\).card=(\d+)",source(m))
    assert ints(ind[k-1])==(int(hit[3]),) and int(hit[1])==2-k and int(hit[2])==24+k
    add("independent.txt",k,m,"spectrum_count",ints(ind[k-1]),"total spectra of the stated parity")
for k,line in enumerate(ind[2:],3):
    c,u,v=ints(line)
    assert c==k-2 and caps[c-1][-1]==u==v
    add("independent.txt",k,records[c-1][4].split("/")[-1][:-5],"row_"+str(c),(c,u,v),"two reference maxima compared to the polynomial extremum")
for k,decl in [(1,"oddCounts"),(2,"evenCounts")]:
    line=lines("witnesses.txt")[k-1]
    cap,degree,*labels=ints(line)
    target=re.search(r"^def "+decl+r" : List Nat := (.+)$",source("ExtremalWitnesses"),re.M)[1]
    assert list(ints(target))==labels and caps[cap-1][-1]==degree and max(labels)==cap
    assert str(degree) in source("PolynomialConsequences").split("theorem fixed_witness_degrees",1)[1].split(":= by",1)[0]
    add("witnesses.txt",k,"ExtremalWitnesses",decl,(cap,degree,*labels),"cap, degree, actual labels")
cert=lines("certificates.txt")
for k,line in enumerate(cert,1):
    if line.startswith("ladder "):
        d,m,*vals=ints(line)
        decl=f"grid_{d}_{m}"
        result=re.search(r"^theorem "+decl+r" : Row (\d+) (\d+) \(by decide\) ([\d ]+) :=",source("LadderSixRows"),re.M)
        assert (d,m)==tuple(map(int,result.groups()[:2])) and tuple(vals)==ints(result[3])
        add("certificates.txt",k,"LadderSixRows",decl,(d,m,*vals),"dimension, side, size, cap, path length, certified defect bound")
    elif line.strip().startswith("exact degrees"):
        d,m=ints(cert[k])[:2]
        result=re.search(r"^theorem exact_degrees : Triple \(grid "+str(d)+" "+str(m)+r" \(by decide\)\) ([\d ]+) :=",source("LadderExactDegrees"),re.M)
        assert ints(result[1])==ints(line)
        add("certificates.txt",k,"LadderExactDegrees","exact_degrees",ints(line),"two exact degrees and defect")
        records[-1][5]=source("LadderExactDegrees").count("\n",0,result.start())+1
        records[-1][6]=f"Grid{d}x{m}.exact_degrees"
    elif line.startswith("height cap"):
        r,cost=ints(line)
        assert cuts[r-1][1]==cost
        add("certificates.txt",k,"CutTableWitnesses",f"row_{r}",(r,cost),"height and maximum total")
    elif k==1:
        assert ints(line)==(258,) and "=258" in source("RootedPrefix7")
        add("certificates.txt",k,"RootedPrefix7","total",(258,),"nontrivial prefix count")
    elif k==3:
        assert ints(line)==(8,38) and "T.card=38" in source("CriticalOrderSupports")
        add("certificates.txt",k,"CriticalOrderSupports","direct_census",(8,38),"degree limit and support count")
    else:
        assert k in (2,4,5) and not ints(line) and line.endswith("passed")
assert len(records)==sum(len(lines(n)) for n in expected)-5

report = root / "logs" / "supplement-reference.tsv"
with report.open(encoding="utf8", newline="") as f:
    recorded = list(csv.reader(f, delimiter="\t"))
expected_header = ["reference","reference line","meaning","matched numbers","Lean source","source line","local declaration"]
if recorded != [expected_header, *[list(map(str, row)) for row in records]]:
    raise ValueError("the source correspondence differs from the published reference index")
evidence = (root / "logs" / "supplement-reference-audit.txt").read_text(encoding="utf8").splitlines()
for name, data in expected.items():
    if "SHA-256 " + hashlib.sha256(data).hexdigest() + "  expected/" + name not in evidence:
        raise ValueError("reference file digest mismatch for " + name)
if "Table SHA-256 " + path_digest(report) not in evidence:
    raise ValueError("published reference index digest mismatch")
print(f"Matched {len(records)} numerical rows across {len(expected)} reference files.")
