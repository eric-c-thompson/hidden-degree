import HiddenDegree.ChoiceCut20Group0
import HiddenDegree.ChoiceCut20Group2
import HiddenDegree.ChoiceCut20Group4
import HiddenDegree.ChoiceCut20Group6

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608


theorem extrema_20 : ExactRow 20 200 10 := by
  apply exact_of_upper (row := row_20) (by simp [table])
  apply all_sets (w := 16) (r := 20) (t := 200) (p := 10)
  intro h bound
  change h<8 at bound
  by_cases side : h<4
  · by_cases side : h<2
    · exact group_20_0 h (by omega) (by omega)
    · exact group_20_2 h (by omega) (by omega)
  · by_cases side : h<6
    · exact group_20_4 h (by omega) (by omega)
    · exact group_20_6 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
