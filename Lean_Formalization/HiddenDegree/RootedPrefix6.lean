import HiddenDegree.RootedPrefix5

namespace HiddenDegree.RootedPrefixCensus
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def level_6 : List Item := []
theorem level_6_ok : level_6.all (checkItem 7 6)=true := by
  rfl
theorem rows_6 : rows 7 6=(level_6.map Prod.fst).toFinset := by
  rw [finite_step rows_5 level_5_ok]
  decide +kernel
theorem card_6 : (rows 7 6).card=0 := by rw [rows_6]; decide +kernel

end HiddenDegree.RootedPrefixCensus
