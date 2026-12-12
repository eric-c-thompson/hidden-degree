import HiddenDegree.CriticalOrderSlices
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem eight_batch_0 : sliceCodes 8 6 0 36=([29, 87, 93, 95, 117, 119, 125, 127, 295, 309, 349, 351, 373, 383, 469, 471, 477, 479, 493, 501, 503, 509, 511] : List Nat).toFinset := by decide +kernel
end HiddenDegree.CriticalRankWords
