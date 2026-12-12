import HiddenDegree.Cap23Data0
import HiddenDegree.Cap23Data17
import HiddenDegree.Cap23Data27
import HiddenDegree.Cap23Data37
import HiddenDegree.ComputedRows
import HiddenDegree.CachedTransitions

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

noncomputable def data (k : Nat) : List Nat :=
  if k<17 then block0[k-0]?.getD [] else
  if k<27 then block17[k-17]?.getD [] else
  if k<37 then block27[k-27]?.getD [] else
  if k<49 then block37[k-37]?.getD [] else
  []

noncomputable def lookup (k j : Nat) := (data k)[j]?.getD 0
noncomputable def closed := lookup 48


noncomputable def masks : List Nat := cachedStripes% 22
theorem masks_valid : Cached.checked 22 masks=true := by decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentyThree
