import HiddenDegree.ChoiceCut19Group0
import HiddenDegree.ChoiceCut19Group2

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608


theorem extrema_19 : ExactRow 19 164 10 := by
  apply exact_of_upper (row := row_19) (by simp [table])
  apply all_sets (w := 16) (r := 19) (t := 164) (p := 10)
  intro h bound
  change h<4 at bound
  by_cases side : h<2
  · exact group_19_0 h (by omega) (by omega)
  · exact group_19_2 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
