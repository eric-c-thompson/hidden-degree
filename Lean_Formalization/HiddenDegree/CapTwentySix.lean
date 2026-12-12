import HiddenDegree.Cap26Closure
import HiddenDegree.SuccessiveCaps
import HiddenDegree.RowBlocks
import HiddenDegree.PolynomialConsequences
import HiddenDegree.ParallelCount
import HiddenDegree.CapTwentyFive

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem cap_26 : extremalDegree 26=108 := by
  apply le_antisymm
  · apply from_previous (ε := 0) (b := 54) (by decide) (by decide)
    · have prev := HiddenDegree.Enumeration.Projected.CapTwentyFive.cap_25
      omega
    · exact upper_sound (d := 25) (by decide) (by decide) (by decide) lookup closed certificate
    · decide
  · exact PolynomialConsequences.witness_cap_lower_bounds.2

end HiddenDegree.Enumeration.Projected.CapTwentySix
