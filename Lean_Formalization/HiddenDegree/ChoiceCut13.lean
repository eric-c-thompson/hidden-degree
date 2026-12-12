import HiddenDegree.CutChoiceCheck
import HiddenDegree.CutExactRow

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

private def cases_13_0 : List Block := [
  (683, [5, 9]),
  (2627, [5, 6]),
  (2731, [5, 9]),
  (3109, [7, 8]),
  (3219, [6, 7]),
  (3412, [4, 8]),
  (3413, [4, 8])]

private theorem checked_13_0 : ValidBlock 13 12 0 74 7 :=
  certify (bs := cases_13_0) (d := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem group_13_0 (h : Nat) (lower : 0≤h) (upper : h<1) : ValidBlock 13 12 h 74 7 := by
  interval_cases h
  · exact checked_13_0

theorem extrema_13 : ExactRow 13 74 7 := by
  apply exact_of_upper (row := row_13) (by simp [table])
  apply all_sets (w := 12) (r := 13) (t := 74) (p := 7)
  intro h bound
  change h<1 at bound
  exact group_13_0 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
