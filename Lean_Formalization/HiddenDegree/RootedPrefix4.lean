import HiddenDegree.RootedPrefix3

namespace HiddenDegree.RootedPrefixCensus
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def block_4_0 : List Item := [([0,1,5,3,4],0),([0,1,5,7,3],0),([0,1,6,4,5],0),([0,1,7,4,5],0)]
private theorem block_4_0_ok : block_4_0.all (checkItem 7 4)=true := by decide +kernel

def block_4_4 : List Item := [([0,1,7,4,6],0),([0,1,7,5,4],64),([0,1,7,5,6],0),([0,1,7,6,4],0)]
private theorem block_4_4_ok : block_4_4.all (checkItem 7 4)=true := by decide +kernel

def block_4_8 : List Item := [([0,2,1,5,7],0),([0,2,1,7,5],0),([0,2,3,1,7],0),([0,2,5,1,3],0)]
private theorem block_4_8_ok : block_4_8.all (checkItem 7 4)=true := by decide +kernel

def block_4_12 : List Item := [([0,2,5,6,1],0),([0,2,6,5,7],2),([0,2,6,7,1],0),([0,2,6,7,5],0)]
private theorem block_4_12_ok : block_4_12.all (checkItem 7 4)=true := by decide +kernel

def block_4_16 : List Item := [([0,2,7,1,3],0),([0,2,7,1,5],0),([0,2,7,3,1],32),([0,2,7,3,5],0)]
private theorem block_4_16_ok : block_4_16.all (checkItem 7 4)=true := by decide +kernel

def block_4_20 : List Item := [([0,2,7,5,1],0),([0,2,7,5,6],0),([0,3,7,1,4],0),([0,3,7,5,1],0)]
private theorem block_4_20_ok : block_4_20.all (checkItem 7 4)=true := by decide +kernel

def block_4_24 : List Item := [([0,4,1,7,6],0),([0,4,2,3,7],0),([0,4,2,7,3],0),([0,4,5,1,7],0)]
private theorem block_4_24_ok : block_4_24.all (checkItem 7 4)=true := by decide +kernel

def block_4_28 : List Item := [([0,4,5,3,7],0),([0,4,5,7,1],0),([0,4,5,7,2],0),([0,4,6,2,5],0)]
private theorem block_4_28_ok : block_4_28.all (checkItem 7 4)=true := by decide +kernel

def block_4_32 : List Item := [([0,4,6,2,7],0),([0,4,6,7,1],0),([0,4,6,7,5],0),([0,4,7,1,3],0)]
private theorem block_4_32_ok : block_4_32.all (checkItem 7 4)=true := by decide +kernel

def block_4_36 : List Item := [([0,4,7,1,5],0),([0,4,7,2,6],0),([0,4,7,3,5],0),([0,4,7,6,2],0)]
private theorem block_4_36_ok : block_4_36.all (checkItem 7 4)=true := by decide +kernel

def block_4_40 : List Item := [([0,5,1,3,7],0),([0,5,3,7,4],0),([0,5,4,1,7],0),([0,5,6,4,1],0)]
private theorem block_4_40_ok : block_4_40.all (checkItem 7 4)=true := by decide +kernel

def block_4_44 : List Item := [([0,5,7,1,4],64),([0,5,7,2,6],0),([0,5,7,3,2],0),([0,5,7,6,2],0)]
private theorem block_4_44_ok : block_4_44.all (checkItem 7 4)=true := by decide +kernel

def block_4_48 : List Item := [([0,5,7,6,4],0),([0,6,1,4,3],0),([0,6,1,5,3],0),([0,6,2,3,7],0)]
private theorem block_4_48_ok : block_4_48.all (checkItem 7 4)=true := by decide +kernel

def block_4_52 : List Item := [([0,6,2,5,3],0),([0,6,2,7,5],0),([0,6,3,1,5],0),([0,6,3,1,7],0)]
private theorem block_4_52_ok : block_4_52.all (checkItem 7 4)=true := by decide +kernel

def block_4_56 : List Item := [([0,6,3,2,7],0),([0,6,3,5,1],0),([0,6,3,7,1],0),([0,6,3,7,2],0)]
private theorem block_4_56_ok : block_4_56.all (checkItem 7 4)=true := by decide +kernel

def block_4_60 : List Item := [([0,6,3,7,5],2),([0,6,4,1,7],8),([0,6,4,3,5],0),([0,6,4,5,1],0)]
private theorem block_4_60_ok : block_4_60.all (checkItem 7 4)=true := by decide +kernel

def block_4_64 : List Item := [([0,6,4,5,7],0),([0,6,4,7,1],0),([0,6,4,7,3],0),([0,6,5,1,3],0)]
private theorem block_4_64_ok : block_4_64.all (checkItem 7 4)=true := by decide +kernel

def block_4_68 : List Item := [([0,6,5,7,2],0),([0,6,5,7,3],0),([0,6,7,1,3],0),([0,6,7,1,4],0)]
private theorem block_4_68_ok : block_4_68.all (checkItem 7 4)=true := by decide +kernel

def block_4_72 : List Item := [([0,6,7,3,1],0),([0,6,7,3,2],0),([0,6,7,5,1],0),([0,7,1,4,3],0)]
private theorem block_4_72_ok : block_4_72.all (checkItem 7 4)=true := by decide +kernel

def block_4_76 : List Item := [([0,7,1,5,4],0),([0,7,1,6,4],0),([0,7,3,1,5],0),([0,7,3,5,2],0)]
private theorem block_4_76_ok : block_4_76.all (checkItem 7 4)=true := by decide +kernel

def block_4_80 : List Item := [([0,7,5,2,6],0),([0,7,5,4,6],0),([0,7,5,6,1],0)]
private theorem block_4_80_ok : block_4_80.all (checkItem 7 4)=true := by decide +kernel

def level_4 : List Item := block_4_0 ++ block_4_4 ++ block_4_8 ++ block_4_12 ++ block_4_16 ++ block_4_20 ++ block_4_24 ++ block_4_28 ++ block_4_32 ++ block_4_36 ++ block_4_40 ++ block_4_44 ++ block_4_48 ++ block_4_52 ++ block_4_56 ++ block_4_60 ++ block_4_64 ++ block_4_68 ++ block_4_72 ++ block_4_76 ++ block_4_80
theorem level_4_ok : level_4.all (checkItem 7 4)=true := by
  simp only [level_4,List.all_append,block_4_0_ok,block_4_4_ok,block_4_8_ok,block_4_12_ok,block_4_16_ok,block_4_20_ok,block_4_24_ok,block_4_28_ok,block_4_32_ok,block_4_36_ok,block_4_40_ok,block_4_44_ok,block_4_48_ok,block_4_52_ok,block_4_56_ok,block_4_60_ok,block_4_64_ok,block_4_68_ok,block_4_72_ok,block_4_76_ok,block_4_80_ok,Bool.and_self]
theorem rows_4 : rows 7 4=(level_4.map Prod.fst).toFinset := by
  rw [finite_step rows_3 level_3_ok]
  decide +kernel
theorem card_4 : (rows 7 4).card=83 := by rw [rows_4]; decide +kernel

end HiddenDegree.RootedPrefixCensus
