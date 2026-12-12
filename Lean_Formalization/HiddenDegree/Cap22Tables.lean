import HiddenDegree.ComputedRows
import HiddenDegree.CachedTransitions

namespace HiddenDegree.Enumeration.Projected.CapTwentyTwo
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

noncomputable def data : List (List Nat) := computedRows% 0 22 39
noncomputable def lookup (k j : Nat) := (data[k]?.getD [])[j]?.getD 0
noncomputable def closed := lookup 40


noncomputable def masks : List Nat := cachedStripes% 21
theorem masks_valid : Cached.checked 21 masks=true := by decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentyTwo
