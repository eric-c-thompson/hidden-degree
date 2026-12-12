import HiddenDegree.RootedPrefix2

namespace HiddenDegree.RootedPrefixCensus
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def block_3_0 : List Item := [([0,1,3,7],0),([0,1,4,3],0),([0,1,4,6],0),([0,1,5,3],16)]
private theorem block_3_0_ok : block_3_0.all (checkItem 7 3)=true := by decide +kernel

def block_3_4 : List Item := [([0,1,5,4],0),([0,1,5,7],8),([0,1,6,4],32),([0,1,6,5],0)]
private theorem block_3_4_ok : block_3_4.all (checkItem 7 3)=true := by decide +kernel

def block_3_8 : List Item := [([0,1,7,3],0),([0,1,7,4],96),([0,1,7,5],80),([0,1,7,6],16)]
private theorem block_3_8_ok : block_3_8.all (checkItem 7 3)=true := by decide +kernel

def block_3_12 : List Item := [([0,2,1,5],128),([0,2,1,6],0),([0,2,1,7],32),([0,2,3,1],128)]
private theorem block_3_12_ok : block_3_12.all (checkItem 7 3)=true := by decide +kernel

def block_3_16 : List Item := [([0,2,3,7],0),([0,2,5,1],8),([0,2,5,3],0),([0,2,5,6],2)]
private theorem block_3_16_ok : block_3_16.all (checkItem 7 3)=true := by decide +kernel

def block_3_20 : List Item := [([0,2,6,1],0),([0,2,6,5],128),([0,2,6,7],34),([0,2,7,1],40)]
private theorem block_3_20_ok : block_3_20.all (checkItem 7 3)=true := by decide +kernel

def block_3_24 : List Item := [([0,2,7,3],34),([0,2,7,5],66),([0,2,7,6],0),([0,3,1,5],0)]
private theorem block_3_24_ok : block_3_24.all (checkItem 7 3)=true := by decide +kernel

def block_3_28 : List Item := [([0,3,1,7],0),([0,3,2,7],0),([0,3,4,1],0),([0,3,5,1],0)]
private theorem block_3_28_ok : block_3_28.all (checkItem 7 3)=true := by decide +kernel

def block_3_32 : List Item := [([0,3,5,2],0),([0,3,5,4],0),([0,3,7,1],16),([0,3,7,2],0)]
private theorem block_3_32_ok : block_3_32.all (checkItem 7 3)=true := by decide +kernel

def block_3_36 : List Item := [([0,3,7,4],0),([0,3,7,5],2),([0,4,1,3],0),([0,4,1,6],0)]
private theorem block_3_36_ok : block_3_36.all (checkItem 7 3)=true := by decide +kernel

def block_3_40 : List Item := [([0,4,1,7],64),([0,4,2,3],128),([0,4,2,5],0),([0,4,2,7],8)]
private theorem block_3_40_ok : block_3_40.all (checkItem 7 3)=true := by decide +kernel

def block_3_44 : List Item := [([0,4,3,1],0),([0,4,3,5],0),([0,4,5,1],128),([0,4,5,2],0)]
private theorem block_3_44_ok : block_3_44.all (checkItem 7 3)=true := by decide +kernel

def block_3_48 : List Item := [([0,4,5,3],128),([0,4,5,7],6),([0,4,6,1],0),([0,4,6,2],160)]
private theorem block_3_48_ok : block_3_48.all (checkItem 7 3)=true := by decide +kernel

def block_3_52 : List Item := [([0,4,6,5],0),([0,4,6,7],34),([0,4,7,1],40),([0,4,7,2],64)]
private theorem block_3_52_ok : block_3_52.all (checkItem 7 3)=true := by decide +kernel

def block_3_56 : List Item := [([0,4,7,3],32),([0,4,7,5],0),([0,4,7,6],4),([0,5,1,3],128)]
private theorem block_3_56_ok : block_3_56.all (checkItem 7 3)=true := by decide +kernel

def block_3_60 : List Item := [([0,5,1,4],0),([0,5,1,7],0),([0,5,2,3],0),([0,5,2,6],0)]
private theorem block_3_60_ok : block_3_60.all (checkItem 7 3)=true := by decide +kernel

def block_3_64 : List Item := [([0,5,3,2],0),([0,5,3,4],0),([0,5,3,7],16),([0,5,4,1],128)]
private theorem block_3_64_ok : block_3_64.all (checkItem 7 3)=true := by decide +kernel

def block_3_68 : List Item := [([0,5,4,6],0),([0,5,4,7],0),([0,5,6,1],0),([0,5,6,2],0)]
private theorem block_3_68_ok : block_3_68.all (checkItem 7 3)=true := by decide +kernel

def block_3_72 : List Item := [([0,5,6,4],2),([0,5,7,1],16),([0,5,7,2],64),([0,5,7,3],4)]
private theorem block_3_72_ok : block_3_72.all (checkItem 7 3)=true := by decide +kernel

def block_3_76 : List Item := [([0,5,7,4],0),([0,5,7,6],20),([0,6,1,3],0),([0,6,1,4],8)]
private theorem block_3_76_ok : block_3_76.all (checkItem 7 3)=true := by decide +kernel

def block_3_80 : List Item := [([0,6,1,5],8),([0,6,2,3],128),([0,6,2,5],8),([0,6,2,7],32)]
private theorem block_3_80_ok : block_3_80.all (checkItem 7 3)=true := by decide +kernel

def block_3_84 : List Item := [([0,6,3,1],160),([0,6,3,2],128),([0,6,3,4],0),([0,6,3,5],2)]
private theorem block_3_84_ok : block_3_84.all (checkItem 7 3)=true := by decide +kernel

def block_3_88 : List Item := [([0,6,3,7],38),([0,6,4,1],128),([0,6,4,3],32),([0,6,4,5],130)]
private theorem block_3_88_ok : block_3_88.all (checkItem 7 3)=true := by decide +kernel

def block_3_92 : List Item := [([0,6,4,7],10),([0,6,5,1],8),([0,6,5,2],0),([0,6,5,3],0)]
private theorem block_3_92_ok : block_3_92.all (checkItem 7 3)=true := by decide +kernel

def block_3_96 : List Item := [([0,6,5,7],12),([0,6,7,1],24),([0,6,7,2],0),([0,6,7,3],6)]
private theorem block_3_96_ok : block_3_96.all (checkItem 7 3)=true := by decide +kernel

def block_3_100 : List Item := [([0,6,7,4],0),([0,6,7,5],2),([0,7,1,3],0),([0,7,1,4],8)]
private theorem block_3_100_ok : block_3_100.all (checkItem 7 3)=true := by decide +kernel

def block_3_104 : List Item := [([0,7,1,5],16),([0,7,1,6],16),([0,7,2,3],0),([0,7,2,5],0)]
private theorem block_3_104_ok : block_3_104.all (checkItem 7 3)=true := by decide +kernel

def block_3_108 : List Item := [([0,7,2,6],0),([0,7,3,1],32),([0,7,3,2],0),([0,7,3,4],0)]
private theorem block_3_108_ok : block_3_108.all (checkItem 7 3)=true := by decide +kernel

def block_3_112 : List Item := [([0,7,3,5],4),([0,7,4,3],0),([0,7,4,5],0),([0,7,4,6],0)]
private theorem block_3_112_ok : block_3_112.all (checkItem 7 3)=true := by decide +kernel

def block_3_116 : List Item := [([0,7,5,1],0),([0,7,5,2],64),([0,7,5,4],64),([0,7,5,6],2)]
private theorem block_3_116_ok : block_3_116.all (checkItem 7 3)=true := by decide +kernel

def block_3_120 : List Item := [([0,7,6,1],0),([0,7,6,2],0),([0,7,6,4],0)]
private theorem block_3_120_ok : block_3_120.all (checkItem 7 3)=true := by decide +kernel

def level_3 : List Item := block_3_0 ++ block_3_4 ++ block_3_8 ++ block_3_12 ++ block_3_16 ++ block_3_20 ++ block_3_24 ++ block_3_28 ++ block_3_32 ++ block_3_36 ++ block_3_40 ++ block_3_44 ++ block_3_48 ++ block_3_52 ++ block_3_56 ++ block_3_60 ++ block_3_64 ++ block_3_68 ++ block_3_72 ++ block_3_76 ++ block_3_80 ++ block_3_84 ++ block_3_88 ++ block_3_92 ++ block_3_96 ++ block_3_100 ++ block_3_104 ++ block_3_108 ++ block_3_112 ++ block_3_116 ++ block_3_120
theorem level_3_ok : level_3.all (checkItem 7 3)=true := by
  simp only [level_3,List.all_append,block_3_0_ok,block_3_4_ok,block_3_8_ok,block_3_12_ok,block_3_16_ok,block_3_20_ok,block_3_24_ok,block_3_28_ok,block_3_32_ok,block_3_36_ok,block_3_40_ok,block_3_44_ok,block_3_48_ok,block_3_52_ok,block_3_56_ok,block_3_60_ok,block_3_64_ok,block_3_68_ok,block_3_72_ok,block_3_76_ok,block_3_80_ok,block_3_84_ok,block_3_88_ok,block_3_92_ok,block_3_96_ok,block_3_100_ok,block_3_104_ok,block_3_108_ok,block_3_112_ok,block_3_116_ok,block_3_120_ok,Bool.and_self]
theorem rows_3 : rows 7 3=(level_3.map Prod.fst).toFinset := by
  rw [finite_step rows_2 level_2_ok]
  decide +kernel
theorem card_3 : (rows 7 3).card=123 := by rw [rows_3]; decide +kernel

end HiddenDegree.RootedPrefixCensus
