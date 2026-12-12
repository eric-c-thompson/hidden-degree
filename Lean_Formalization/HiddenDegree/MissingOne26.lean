import HiddenDegree.MissingOne
import HiddenDegree.CountHalves
import HiddenDegree.Cap26Closure
import Batteries.Tactic.OpenPrivate

namespace HiddenDegree.Enumeration.Projected
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem missing_one_26 : (missingOne 26).card=2763502 := by
  rw [missing_count (M := 26) (d := 25) (b := 54) (by decide) (by decide)
    CapTwentySix.lookup CapTwentySix.closed CapTwentySix.certificate,ParallelCount.split25]
  decide +kernel

end HiddenDegree.Enumeration.Projected
