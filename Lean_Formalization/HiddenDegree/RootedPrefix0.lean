import HiddenDegree.RootedPrefixStep

namespace HiddenDegree.RootedPrefixCensus
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def block_0_0 : List Item := [([0],254)]
private theorem block_0_0_ok : block_0_0.all (checkItem 7 0)=true := by decide +kernel

def level_0 : List Item := block_0_0
theorem level_0_ok : level_0.all (checkItem 7 0)=true := by
  simp only [level_0,List.all_append,block_0_0_ok,Bool.and_self]
theorem rows_0 : rows 7 0=(level_0.map Prod.fst).toFinset := by
  decide
theorem card_0 : (rows 7 0).card=1 := by rw [rows_0]; decide +kernel

end HiddenDegree.RootedPrefixCensus
