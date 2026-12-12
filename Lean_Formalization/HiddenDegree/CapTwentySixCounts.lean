import HiddenDegree.CountHalves
import HiddenDegree.Cap26Closure
import Batteries.Tactic.OpenPrivate

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem spectrum_count : (paritySpectra 0 26).card=6460652 := by
  rw [ParallelCount.checked_count (d := 25) (b := 54) (ε := 0) (M := 26)
    (by decide) (by decide) (by decide) (by decide) (by decide) lookup closed certificate,
    ParallelCount.split25]
  decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentySix
