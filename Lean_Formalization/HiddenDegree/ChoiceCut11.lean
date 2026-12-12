import HiddenDegree.CutChoiceCheck
import HiddenDegree.CutExactRow

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

private def cases_11_0 : List Block := [
  (265, [5, 6, 10]),
  (401, [3, 4, 6]),
  (550, [5, 7, 8]),
  (578, [1, 5, 6]),
  (579, [5, 6]),
  (777, [5, 6])]

private theorem checked_11_0 : ValidBlock 11 10 0 52 6 :=
  certify (bs := cases_11_0) (d := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem group_11_0 (h : Nat) (lower : 0≤h) (upper : h<1) : ValidBlock 11 10 h 52 6 := by
  interval_cases h
  · exact checked_11_0

theorem extrema_11 : ExactRow 11 52 6 := by
  apply exact_of_upper (row := row_11) (by simp [table])
  apply all_sets (w := 10) (r := 11) (t := 52) (p := 6)
  intro h bound
  change h<1 at bound
  exact group_11_0 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
