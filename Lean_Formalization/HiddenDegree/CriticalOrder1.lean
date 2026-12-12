import HiddenDegree.CriticalOrderCounts
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

def masks_1 : Finset Nat := ([2] : List Nat).toFinset
private theorem spatial_1 : spatialMasks 1=([2] : List Nat).toFinset := by decide +kernel
theorem direct_1 : through 1=masks_1 := by
  rw [through_succ 0,spatial_1]
  decide +kernel
theorem graph_1 : CriticalOrderGraph.allMasks 8 1=masks_1 := by decide +kernel
end HiddenDegree.CriticalRankWords
