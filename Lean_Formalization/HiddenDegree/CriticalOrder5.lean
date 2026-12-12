import HiddenDegree.CriticalOrder4
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

def masks_5 : Finset Nat := ([2, 7, 14, 29, 31, 42, 62] : List Nat).toFinset
private theorem spatial_5 : spatialMasks 5=([14, 42, 62] : List Nat).toFinset := by decide +kernel
theorem direct_5 : through 5=masks_5 := by
  rw [through_succ 4,direct_4,spatial_5]
  decide +kernel
theorem graph_5 : CriticalOrderGraph.allMasks 8 5=masks_5 := by decide +kernel
end HiddenDegree.CriticalRankWords
