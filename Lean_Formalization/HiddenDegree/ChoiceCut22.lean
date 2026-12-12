import HiddenDegree.ChoiceCut22Group0
import HiddenDegree.ChoiceCut22Group2
import HiddenDegree.ChoiceCut22Group4
import HiddenDegree.ChoiceCut22Group6
import HiddenDegree.ChoiceCut22Group8
import HiddenDegree.ChoiceCut22Group10
import HiddenDegree.ChoiceCut22Group12
import HiddenDegree.ChoiceCut22Group14
import HiddenDegree.ChoiceCut22Group16
import HiddenDegree.ChoiceCut22Group18
import HiddenDegree.ChoiceCut22Group20
import HiddenDegree.ChoiceCut22Group22
import HiddenDegree.ChoiceCut22Group24
import HiddenDegree.ChoiceCut22Group26
import HiddenDegree.ChoiceCut22Group28
import HiddenDegree.ChoiceCut22Group30

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608


theorem extrema_22 : ExactRow 22 242 11 := by
  apply exact_of_upper (row := row_22) (by simp [table])
  apply all_sets (w := 16) (r := 22) (t := 242) (p := 11)
  intro h bound
  change h<32 at bound
  by_cases side : h<16
  · by_cases side : h<8
    · by_cases side : h<4
      · by_cases side : h<2
        · exact group_22_0 h (by omega) (by omega)
        · exact group_22_2 h (by omega) (by omega)
      · by_cases side : h<6
        · exact group_22_4 h (by omega) (by omega)
        · exact group_22_6 h (by omega) (by omega)
    · by_cases side : h<12
      · by_cases side : h<10
        · exact group_22_8 h (by omega) (by omega)
        · exact group_22_10 h (by omega) (by omega)
      · by_cases side : h<14
        · exact group_22_12 h (by omega) (by omega)
        · exact group_22_14 h (by omega) (by omega)
  · by_cases side : h<24
    · by_cases side : h<20
      · by_cases side : h<18
        · exact group_22_16 h (by omega) (by omega)
        · exact group_22_18 h (by omega) (by omega)
      · by_cases side : h<22
        · exact group_22_20 h (by omega) (by omega)
        · exact group_22_22 h (by omega) (by omega)
    · by_cases side : h<28
      · by_cases side : h<26
        · exact group_22_24 h (by omega) (by omega)
        · exact group_22_26 h (by omega) (by omega)
      · by_cases side : h<30
        · exact group_22_28 h (by omega) (by omega)
        · exact group_22_30 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
