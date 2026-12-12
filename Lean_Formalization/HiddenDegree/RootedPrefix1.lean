import HiddenDegree.RootedPrefix0

namespace HiddenDegree.RootedPrefixCensus
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def block_1_0 : List Item := [([0,1],248),([0,2],234),([0,3],182),([0,4],238)]
private theorem block_1_0_ok : block_1_0.all (checkItem 7 1)=true := by decide +kernel

def block_1_4 : List Item := [([0,5],222),([0,6],190),([0,7],126)]
private theorem block_1_4_ok : block_1_4.all (checkItem 7 1)=true := by decide +kernel

def level_1 : List Item := block_1_0 ++ block_1_4
theorem level_1_ok : level_1.all (checkItem 7 1)=true := by
  simp only [level_1,List.all_append,block_1_0_ok,block_1_4_ok,Bool.and_self]
theorem rows_1 : rows 7 1=(level_1.map Prod.fst).toFinset := by
  rw [finite_step rows_0 level_0_ok]
  decide +kernel
theorem card_1 : (rows 7 1).card=7 := by rw [rows_1]; decide +kernel

end HiddenDegree.RootedPrefixCensus
