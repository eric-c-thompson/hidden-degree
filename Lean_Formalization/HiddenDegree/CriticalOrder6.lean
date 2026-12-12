import HiddenDegree.CriticalOrder5
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

def masks_6 : Finset Nat := ([2, 7, 14, 29, 31, 42, 62, 87, 93, 117, 125, 127] : List Nat).toFinset
private theorem spatial_6 : spatialMasks 6=([29, 31, 87, 93, 117, 125, 127] : List Nat).toFinset := by decide +kernel
theorem direct_6 : through 6=masks_6 := by
  rw [through_succ 5,direct_5,spatial_6]
  decide +kernel
theorem graph_6 : CriticalOrderGraph.allMasks 8 6=masks_6 := by decide +kernel
end HiddenDegree.CriticalRankWords
