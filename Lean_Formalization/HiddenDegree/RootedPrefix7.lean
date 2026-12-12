import HiddenDegree.RootedPrefix6

namespace HiddenDegree.RootedPrefixCensus
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def level_7 : List Item := []
theorem level_7_ok : level_7.all (checkItem 7 7)=true := by
  rfl
theorem rows_7 : rows 7 7=(level_7.map Prod.fst).toFinset := by
  rw [finite_step rows_6 level_6_ok]
  decide +kernel
theorem card_7 : (rows 7 7).card=0 := by rw [rows_7]; decide +kernel

theorem census : ((List.range 7).map fun n => (rows 7 (n+1)).card)=[7,39,123,83,6,0,0] := by
  change [(rows 7 1).card,(rows 7 2).card,(rows 7 3).card,(rows 7 4).card,(rows 7 5).card,(rows 7 6).card,(rows 7 7).card]=_
  rw [card_1,card_2,card_3,card_4,card_5,card_6,card_7]

theorem total : (((List.range 7).map fun n => (rows 7 (n+1)).card).sum)=258 := by rw [census]; decide

end HiddenDegree.RootedPrefixCensus
