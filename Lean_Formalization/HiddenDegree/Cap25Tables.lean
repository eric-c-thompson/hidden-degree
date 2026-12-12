import HiddenDegree.Cap25Data0
import HiddenDegree.Cap25Data14
import HiddenDegree.Cap25Data21
import HiddenDegree.Cap25Data27
import HiddenDegree.Cap25Data33
import HiddenDegree.Cap25Data39
import HiddenDegree.Cap25Data45
import HiddenDegree.Cap25Data49
import HiddenDegree.ComputedRows
import HiddenDegree.CachedTransitions
import HiddenDegree.ThirteenEndpoints

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

noncomputable def data (k : Nat) : List Nat :=
  if k<14 then block0[k-0]?.getD [] else
  if k<21 then block14[k-14]?.getD [] else
  if k<27 then block21[k-21]?.getD [] else
  if k<33 then block27[k-27]?.getD [] else
  if k<39 then block33[k-33]?.getD [] else
  if k<45 then block39[k-39]?.getD [] else
  if k<49 then block45[k-45]?.getD [] else
  if k<53 then block49[k-49]?.getD [] else
  []

noncomputable def lookup (k j : Nat) := (data k)[j]?.getD 0
noncomputable def closed := lookup 52


noncomputable def masks : List Nat := cachedStripes% 24
theorem masks_valid : Cached.checked 24 masks=true := by decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentyFive
