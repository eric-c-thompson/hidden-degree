import HiddenDegree.RootedPrefix1

namespace HiddenDegree.RootedPrefixCensus
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def block_2_0 : List Item := [([0,1,3],128),([0,1,4],72),([0,1,5],152),([0,1,6],48)]
private theorem block_2_0_ok : block_2_0.all (checkItem 7 2)=true := by decide +kernel

def block_2_4 : List Item := [([0,1,7],120),([0,2,1],224),([0,2,3],130),([0,2,5],74)]
private theorem block_2_4_ok : block_2_4.all (checkItem 7 2)=true := by decide +kernel

def block_2_8 : List Item := [([0,2,6],162),([0,2,7],106),([0,3,1],160),([0,3,2],128)]
private theorem block_2_8_ok : block_2_8.all (checkItem 7 2)=true := by decide +kernel

def block_2_12 : List Item := [([0,3,4],2),([0,3,5],22),([0,3,7],54),([0,4,1],200)]
private theorem block_2_12_ok : block_2_12.all (checkItem 7 2)=true := by decide +kernel

def block_2_16 : List Item := [([0,4,2],168),([0,4,3],34),([0,4,5],142),([0,4,6],166)]
private theorem block_2_16_ok : block_2_16.all (checkItem 7 2)=true := by decide +kernel

def block_2_20 : List Item := [([0,4,7],110),([0,5,1],152),([0,5,2],72),([0,5,3],148)]
private theorem block_2_20_ok : block_2_20.all (checkItem 7 2)=true := by decide +kernel

def block_2_24 : List Item := [([0,5,4],194),([0,5,6],22),([0,5,7],94),([0,6,1],56)]
private theorem block_2_24_ok : block_2_24.all (checkItem 7 2)=true := by decide +kernel

def block_2_28 : List Item := [([0,6,2],168),([0,6,3],182),([0,6,4],170),([0,6,5],142)]
private theorem block_2_28_ok : block_2_28.all (checkItem 7 2)=true := by decide +kernel

def block_2_32 : List Item := [([0,6,7],62),([0,7,1],120),([0,7,2],104),([0,7,3],54)]
private theorem block_2_32_ok : block_2_32.all (checkItem 7 2)=true := by decide +kernel

def block_2_36 : List Item := [([0,7,4],104),([0,7,5],86),([0,7,6],22)]
private theorem block_2_36_ok : block_2_36.all (checkItem 7 2)=true := by decide +kernel

def level_2 : List Item := block_2_0 ++ block_2_4 ++ block_2_8 ++ block_2_12 ++ block_2_16 ++ block_2_20 ++ block_2_24 ++ block_2_28 ++ block_2_32 ++ block_2_36
theorem level_2_ok : level_2.all (checkItem 7 2)=true := by
  simp only [level_2,List.all_append,block_2_0_ok,block_2_4_ok,block_2_8_ok,block_2_12_ok,block_2_16_ok,block_2_20_ok,block_2_24_ok,block_2_28_ok,block_2_32_ok,block_2_36_ok,Bool.and_self]
theorem rows_2 : rows 7 2=(level_2.map Prod.fst).toFinset := by
  rw [finite_step rows_1 level_1_ok]
  decide +kernel
theorem card_2 : (rows 7 2).card=39 := by rw [rows_2]; decide +kernel

end HiddenDegree.RootedPrefixCensus
