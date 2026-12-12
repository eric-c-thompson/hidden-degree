"""Produce candidate numeric entries. Each table has a Lean proof obligation."""
from pathlib import Path
from functools import lru_cache
import argparse
from word_source import Words, encode_table

work=Path(__file__).resolve().parent

def candidates(cap,parity,projected):
    last=cap//2
    width_bits=max(1,parity+2*last-1) if projected else 1+max(cap,parity+2*last)
    width=1<<width_bits
    @lru_cache(None)
    def stripe(k):
        stride=1<<k
        block=((1<<stride)-1)<<stride
        span=2*stride
        while span<width:
            block |= block<<span
            span*=2
        return block
    def add(f,k):
        if projected:
            if k == (1 if parity==0 else 2):
                k=0
            elif k>=3:
                k-=2
            else:
                return f
        return (f | (f<<(1<<k))) & stripe(k)
    rows=[]
    dest=1-parity
    previous=0
    best=0
    new_mask=None
    for b in range(200):
        row=[0]*(last+1)
        for j in reversed(range(last+1)):
            res=(1 if projected else (1<<(1<<parity))) if j==0 else 0
            for i in range(last+1):
                cost=max(0,j-i)
                if parity+2*j>cap or i==j or (parity==0 and j==0) or cost>b:
                    continue
                f=rows[b-cost][i] if cost else row[i]
                res |= add(add(f,parity+i+j),parity+2*j)
            row[j]=res
        rows.append(row)
        term=row[dest] if dest<=last else 0
        change=term^previous
        if change:
            best=b
            new_mask=(change&-change).bit_length()-1
        previous=term
        window=max(1,last)
        if len(rows)>window and all(row==v for v in rows[-1-window:-1]):
            return width_bits,rows[:best+1],row,best,new_mask
    raise ValueError(cap)

def literal(xs):
    return "["+",".join(literal(x) if isinstance(x,list) else hex(x) for x in xs)+"]"

preamble="""import HiddenDegree.FiniteLowerCertificate

namespace HiddenDegree.Enumeration.Packed.SmallCaps
open PolynomialFibers

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def cell (table : List (List Nat)) (b j : Nat) : Nat :=
  (table[b]?.getD [])[j]?.getD 0
private def entry (row : List Nat) (j : Nat) : Nat := row[j]?.getD 0
"""
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first",type=int,default=1)
    parser.add_argument("--last",type=int,default=8)
    parser.add_argument("--module",default="SmallCaps")
    parser.add_argument("--projected",action="store_true")
    parser.add_argument("--shared",action="store_true")
    parser.add_argument("--compact",action="store_true")
    parser.add_argument("--output-dir",type=Path,required=True)
    args=parser.parse_args()
    assert args.module.isidentifier() and 1<=args.first<=args.last<=26
    module_ns=("Projected." if args.projected else "Packed.")+args.module
    header=preamble.replace("Packed.SmallCaps",module_ns)
    if args.compact:
        header=header.replace("namespace HiddenDegree","import HiddenDegree.CertificateLiteral\n\nnamespace HiddenDegree")
    if args.projected:
        header=header.replace("FiniteLowerCertificate","ProjectedCertificate")
        header=header.replace("set_option maxRecDepth","open Packed (Has extremal_upper CoversAt)\n\nset_option maxRecDepth")
    if args.compact:
        header=header.replace("set_option maxRecDepth","set_option exponentiation.threshold 67108864\nset_option maxRecDepth")
    paragraphs=[header]
    for cap in range(args.first,args.last+1):
        bests=[]
        for parity in [0,1]:
            d,rows,stable,b,m=candidates(cap,parity,args.projected)
            tag=f"c{cap}p{parity}"
            if args.compact:
                packed=encode_table(rows+[stable])
                paragraphs.append(f'private def {tag}Data : List (List Nat) := maskRows% "{packed}"')
                table=tag+"Data"
                fixed=f"({tag}Data[{len(rows)}]?.getD [])"
            elif args.shared:
                writer=Words(tag)
                table, fixed=writer.table(rows), writer.table(stable)
                paragraphs.extend(writer.declarations)
            else:
                table, fixed=literal(rows), literal(stable)
            upper_hypotheses="(by decide) "* (3 if args.projected else 1)
            lower_hypotheses="(by decide) "* (5 if args.projected else 4)
            paragraphs.extend([f"private def {tag} := cell {table}",
                      f"private def {tag}Closed := entry {fixed}",
                      f"private theorem {tag}Cert : upperCheck {d} {parity} {cap} {b} {tag} {tag}Closed=true := by decide",
                      f"private theorem {tag}Upper : CoversAt {parity} {cap} {b} := upper_sound (d := {d}) {upper_hypotheses}_ _ {tag}Cert"])
            degree=2*b+parity if m is not None else 0
            bests.append((degree,b))
            if degree:
                mask_name="P" if args.projected else "B"
                paragraphs.append(f"""private theorem {tag}Lower : {degree}≤extremalDegree {cap} := by
  apply checked_lower (d := {d}) (ε := {parity}) (M := {cap}) (b := {b}) ({mask_name} := {m})
    {lower_hypotheses}{tag}
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp {tag}Cert).1).1
  · unfold Has; decide
  · {('intro impossible; omega' if b==0 else 'intro _; unfold Has; decide')}""")
        side=max(range(2),key=lambda a:bests[a][0])
        maxdeg=bests[side][0]
        paragraphs.append(f"""theorem cap_{cap} : extremalDegree {cap}={maxdeg} :=
  le_antisymm (extremal_upper c{cap}p0Upper c{cap}p1Upper (by decide) (by decide)) c{cap}p{side}Lower""")
    paragraphs.append("end HiddenDegree.Enumeration."+module_ns)
    args.output_dir.mkdir(parents=True,exist_ok=True)
    output=args.output_dir/(args.module+".lean")
    if output.exists():
        raise FileExistsError(output)
    output.write_text("\n\n".join(paragraphs)+"\n",encoding="utf-8",newline="\r\n")

if __name__ == '__main__':
    main()
