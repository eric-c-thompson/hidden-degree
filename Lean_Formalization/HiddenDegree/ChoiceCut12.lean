import HiddenDegree.CutChoiceCheck
import HiddenDegree.CutExactRow

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

private def cases_12_0 : List Block := [
  (705, [5, 11]),
  (1050, [1, 7]),
  (1105, [4, 6, 8]),
  (1365, [4, 8])]

private theorem checked_12_0 : ValidBlock 12 11 0 72 6 :=
  certify (bs := cases_12_0) (d := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem group_12_0 (h : Nat) (lower : 0≤h) (upper : h<1) : ValidBlock 12 11 h 72 6 := by
  interval_cases h
  · exact checked_12_0

theorem extrema_12 : ExactRow 12 72 6 := by
  apply exact_of_upper (row := row_12) (by simp [table])
  apply all_sets (w := 11) (r := 12) (t := 72) (p := 6)
  intro h bound
  change h<1 at bound
  exact group_12_0 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
