import HiddenDegree.CriticalOrder3
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

def masks_4 : Finset Nat := ([2, 7, 14, 29, 31] : List Nat).toFinset
private theorem spatial_4 : spatialMasks 4=([29, 31] : List Nat).toFinset := by decide +kernel
theorem direct_4 : through 4=masks_4 := by
  rw [through_succ 3,direct_3,spatial_4]
  decide +kernel
theorem graph_4 : CriticalOrderGraph.allMasks 8 4=masks_4 := by decide +kernel
end HiddenDegree.CriticalRankWords
