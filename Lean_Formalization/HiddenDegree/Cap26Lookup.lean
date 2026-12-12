import HiddenDegree.CachedTransitions
import HiddenDegree.Cap26Data0
import HiddenDegree.Cap26Data1
import HiddenDegree.Cap26Data2
import HiddenDegree.Cap26Data3
import HiddenDegree.Cap26Data4
import HiddenDegree.Cap26Data5
import HiddenDegree.RowBlocks

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

noncomputable def masks : List Nat := cachedStripes% 25
theorem masks_valid : Cached.checked 25 masks=true := by decide +kernel

noncomputable def data (k : Nat) : List Nat :=
  if k<18 then (block0[k-0]?).getD [] else
  if k<26 then (block18[k-18]?).getD [] else
  if k<34 then (block26[k-26]?).getD [] else
  if k<42 then (block34[k-34]?).getD [] else
  if k<49 then (block42[k-42]?).getD [] else
  if k<56 then (block49[k-49]?).getD [] else
  []

noncomputable def lookup (k j : Nat) := ((data k)[j]?).getD 0
noncomputable def closed := lookup 55

end HiddenDegree.Enumeration.Projected.CapTwentySix
