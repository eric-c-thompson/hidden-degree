import HiddenDegree.ChoiceCut21Group0
import HiddenDegree.ChoiceCut21Group2
import HiddenDegree.ChoiceCut21Group4
import HiddenDegree.ChoiceCut21Group6
import HiddenDegree.ChoiceCut21Group8
import HiddenDegree.ChoiceCut21Group10
import HiddenDegree.ChoiceCut21Group12
import HiddenDegree.ChoiceCut21Group14

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608


theorem extrema_21 : ExactRow 21 202 11 := by
  apply exact_of_upper (row := row_21) (by simp [table])
  apply all_sets (w := 16) (r := 21) (t := 202) (p := 11)
  intro h bound
  change h<16 at bound
  by_cases side : h<8
  · by_cases side : h<4
    · by_cases side : h<2
      · exact group_21_0 h (by omega) (by omega)
      · exact group_21_2 h (by omega) (by omega)
    · by_cases side : h<6
      · exact group_21_4 h (by omega) (by omega)
      · exact group_21_6 h (by omega) (by omega)
  · by_cases side : h<12
    · by_cases side : h<10
      · exact group_21_8 h (by omega) (by omega)
      · exact group_21_10 h (by omega) (by omega)
    · by_cases side : h<14
      · exact group_21_12 h (by omega) (by omega)
      · exact group_21_14 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
