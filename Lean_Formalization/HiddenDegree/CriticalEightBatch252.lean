import HiddenDegree.CriticalOrderSlices
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem eight_batch_252 : sliceCodes 8 6 252 29=([31, 87, 95, 117, 119, 125, 127, 351, 471, 479, 501, 509, 511] : List Nat).toFinset := by decide +kernel
end HiddenDegree.CriticalRankWords
