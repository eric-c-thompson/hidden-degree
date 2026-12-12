import HiddenDegree.ParallelCut10Group0

namespace HiddenDegree.CutParallelCoverage
open CutParallelGates CutParallelTally Walk
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

theorem universal_10 {A : Finset Nat} (real : OddWalkRealizable A.toList) (hit : Reaches A.toList 0 10)
    (cap : ∀ x,Reaches A.toList 0 x → x≤10) :
    independentWitnessCost A.toList≤50 ∧ ∀ j<10,crossingMultiplicity A.toList j≤5 := by
  apply universal (d := 9) _ real hit cap
  intro h bound
  change h<1 at bound
  exact group_10_0 h (by omega) (by omega)

end HiddenDegree.CutParallelCoverage
