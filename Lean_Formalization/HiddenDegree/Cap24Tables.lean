import HiddenDegree.Cap24Data0
import HiddenDegree.Cap24Data17
import HiddenDegree.Cap24Data25
import HiddenDegree.Cap24Data33
import HiddenDegree.Cap24Data40
import HiddenDegree.Cap24Data46
import HiddenDegree.ComputedRows
import HiddenDegree.CachedTransitions
import HiddenDegree.ThirteenEndpoints

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

noncomputable def data (k : Nat) : List Nat :=
  if k<17 then block0[k-0]?.getD [] else
  if k<25 then block17[k-17]?.getD [] else
  if k<33 then block25[k-25]?.getD [] else
  if k<40 then block33[k-33]?.getD [] else
  if k<46 then block40[k-40]?.getD [] else
  if k<50 then block46[k-46]?.getD [] else
  []

noncomputable def lookup (k j : Nat) := (data k)[j]?.getD 0
noncomputable def closed := lookup 49


noncomputable def masks : List Nat := cachedStripes% 23
theorem masks_valid : Cached.checked 23 masks=true := by decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentyFour
