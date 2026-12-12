import HiddenDegree.RootedPrefix4

namespace HiddenDegree.RootedPrefixCensus
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def block_5_0 : List Item := [([0,1,7,5,4,6],0),([0,2,6,5,7,1],0),([0,2,7,3,1,5],0),([0,5,7,1,4,6],0)]
private theorem block_5_0_ok : block_5_0.all (checkItem 7 5)=true := by decide +kernel

def block_5_4 : List Item := [([0,6,3,7,5,1],0),([0,6,4,1,7,3],0)]
private theorem block_5_4_ok : block_5_4.all (checkItem 7 5)=true := by decide +kernel

def level_5 : List Item := block_5_0 ++ block_5_4
theorem level_5_ok : level_5.all (checkItem 7 5)=true := by
  simp only [level_5,List.all_append,block_5_0_ok,block_5_4_ok,Bool.and_self]
theorem rows_5 : rows 7 5=(level_5.map Prod.fst).toFinset := by
  rw [finite_step rows_4 level_4_ok]
  decide +kernel
theorem card_5 : (rows 7 5).card=6 := by rw [rows_5]; decide +kernel

end HiddenDegree.RootedPrefixCensus
