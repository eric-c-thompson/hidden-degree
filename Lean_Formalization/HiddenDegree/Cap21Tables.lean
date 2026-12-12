import HiddenDegree.CachedTransitions
import HiddenDegree.ComputedRows

namespace HiddenDegree.Enumeration.Projected.CapTwentyOne
open PolynomialFibers
open Packed (Has)

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

noncomputable def masks : List Nat := cachedStripes% 20
theorem masks_valid : Cached.checked 20 masks=true := by decide +kernel

noncomputable def data : List (List Nat) := computedRows% 1 21 38
noncomputable def lookup (b j : Nat) := (data[b]?.getD [])[j]?.getD 0
noncomputable def closed := lookup 39

end HiddenDegree.Enumeration.Projected.CapTwentyOne
