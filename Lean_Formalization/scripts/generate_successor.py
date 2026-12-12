"""Generate a single parity certificate; the other parity reduces to the previous cap."""
import argparse
from pathlib import Path
from generate_cap_certificate import candidates
from word_source import encode_table

work=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("cap",type=int)
parser.add_argument("previous_module")
parser.add_argument("module")
parser.add_argument("--output-dir",type=Path,required=True)
args=parser.parse_args()
m=args.cap
prior=args.previous_module
mod=args.module
assert 2<=m<=26 and prior.isidentifier() and mod.isidentifier()
e=m%2
d,rows,closed,b,witness=candidates(m,e,True)
degree=2*b+e
rows.append(closed)
data=encode_table(rows)
src=f"""import HiddenDegree.CertificateLiteral
import HiddenDegree.SuccessiveCaps
import HiddenDegree.{prior}

namespace HiddenDegree.Enumeration.Projected.{mod}
open PolynomialFibers
open Packed (Has CoversAt)

set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private def data : List (List Nat) := maskRows% "{data}"
private def lookup (a j : Nat) := (data[a]?.getD [])[j]?.getD 0
private def closed := lookup {b+1}
private theorem certificate : upperCheck {d} {e} {m} {b} lookup closed=true := by decide

theorem cap_{m} : extremalDegree {m}={degree} := by
  apply le_antisymm
  · apply from_previous (ε := {e}) (b := {b}) (by decide) (by decide)
    · have prior := HiddenDegree.Enumeration.Projected.{prior}.cap_{m-1}
      omega
    · exact upper_sound (d := {d}) (by decide) (by decide) (by decide) lookup closed certificate
    · decide
  · apply checked_lower (d := {d}) (ε := {e}) (M := {m}) (b := {b}) (P := {witness})
      (by decide) (by decide) (by decide) (by decide) (by decide) lookup
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp certificate).1).1
    · unfold Has; decide
    · intro _; unfold Has; decide

end HiddenDegree.Enumeration.Projected.{mod}
"""
args.output_dir.mkdir(parents=True,exist_ok=True)
output=args.output_dir/(mod+".lean")
if output.exists():
    raise FileExistsError(output)
output.write_text(src,encoding="utf-8",newline="\r\n")
print(f"Candidate at cap {m}: parity {e}, budget {b}, {degree}, {len(data)} encoded digits.",flush=True)
