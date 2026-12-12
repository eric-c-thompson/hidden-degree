import HiddenDegree.CutBlocks

namespace HiddenDegree.FiniteCutUpper

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem cut_8_4 : block 8 32 4 4 ({7} : Finset Nat)=true := by decide +kernel

theorem cut_8_5 : block 8 32 4 4 ({5,7} : Finset Nat)=true := by decide +kernel

theorem cut_8_6 : block 8 32 4 4 ({6,7} : Finset Nat)=true := by decide +kernel

theorem cut_8_7 : block 8 32 4 4 ({5,6,7} : Finset Nat)=true := by decide +kernel

end HiddenDegree.FiniteCutUpper
