import HiddenDegree.CriticalOrder2
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

def masks_3 : Finset Nat := ([2, 7, 14] : List Nat).toFinset
private theorem spatial_3 : spatialMasks 3=([14] : List Nat).toFinset := by decide +kernel
theorem direct_3 : through 3=masks_3 := by
  rw [through_succ 2,direct_2,spatial_3]
  decide +kernel
theorem graph_3 : CriticalOrderGraph.allMasks 8 3=masks_3 := by decide +kernel
end HiddenDegree.CriticalRankWords
