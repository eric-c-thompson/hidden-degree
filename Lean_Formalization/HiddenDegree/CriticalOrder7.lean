import HiddenDegree.CriticalOrder6
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

def masks_7 : Finset Nat := ([2, 7, 14, 29, 31, 42, 46, 58, 62, 87, 93, 117, 125, 127, 146, 174, 190, 234, 238, 250, 254] : List Nat).toFinset
private theorem spatial_7 : spatialMasks 7=([14, 42, 46, 58, 62, 146, 174, 190, 234, 238, 250, 254] : List Nat).toFinset := by decide +kernel
theorem direct_7 : through 7=masks_7 := by
  rw [through_succ 6,direct_6,spatial_7]
  decide +kernel
theorem graph_7 : CriticalOrderGraph.allMasks 8 7=masks_7 := by decide +kernel
end HiddenDegree.CriticalRankWords
