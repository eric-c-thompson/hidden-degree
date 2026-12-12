import HiddenDegree.MissingOne
import HiddenDegree.CapTwenty
import Batteries.Tactic.OpenPrivate

namespace HiddenDegree.Enumeration.Projected
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

open private lookup closed certificate from HiddenDegree.CapTwenty in
theorem missing_one_20 : (missingOne 20).card=45272 := by
  rw [missing_count (M := 20) (d := 19) (b := 35) (by decide) (by decide)
    lookup closed certificate]
  decide +kernel

end HiddenDegree.Enumeration.Projected
