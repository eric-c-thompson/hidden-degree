import HiddenDegree.CutBlocks

namespace HiddenDegree.FiniteCutUpper

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem cut_8_0 : block 8 32 4 4 (∅ : Finset Nat)=true := by decide +kernel

theorem cut_8_1 : block 8 32 4 4 ({5} : Finset Nat)=true := by decide +kernel

theorem cut_8_2 : block 8 32 4 4 ({6} : Finset Nat)=true := by decide +kernel

theorem cut_8_3 : block 8 32 4 4 ({5,6} : Finset Nat)=true := by decide +kernel

end HiddenDegree.FiniteCutUpper
