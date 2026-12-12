import HiddenDegree.CriticalOrder1
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

def masks_2 : Finset Nat := ([2, 7] : List Nat).toFinset
private theorem spatial_2 : spatialMasks 2=([7] : List Nat).toFinset := by decide +kernel
theorem direct_2 : through 2=masks_2 := by
  rw [through_succ 1,direct_1,spatial_2]
  decide +kernel
theorem graph_2 : CriticalOrderGraph.allMasks 8 2=masks_2 := by decide +kernel
end HiddenDegree.CriticalRankWords
