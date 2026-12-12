import HiddenDegree.CutChoiceCheck
import HiddenDegree.CutExactRow

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

private def cases_9_0 : List Block := [
  (43, [5]),
  (171, [5]),
  (212, [4]),
  (213, [4])]

private theorem checked_9_0 : ValidBlock 9 8 0 34 5 :=
  certify (bs := cases_9_0) (d := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem group_9_0 (h : Nat) (lower : 0≤h) (upper : h<1) : ValidBlock 9 8 h 34 5 := by
  interval_cases h
  · exact checked_9_0

theorem extrema_9 : ExactRow 9 34 5 := by
  apply exact_of_upper (row := row_9) (by simp [table])
  apply all_sets (w := 8) (r := 9) (t := 34) (p := 5)
  intro h bound
  change h<1 at bound
  exact group_9_0 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
