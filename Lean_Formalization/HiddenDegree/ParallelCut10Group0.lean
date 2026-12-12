import HiddenDegree.CutParallelCoverage

namespace HiddenDegree.CutParallelCoverage
open CutParallelGates CutParallelTally Walk
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

private theorem chunk_10_0 (i : Nat) (hi : i<2^9) (yes : (flagged 10 9 0 50 5).testBit i=true) :
    FiniteCutUpper.fixed 10 50 5 (V 10 ((0 <<< 9) ||| i))=true := by
  apply chunk (is := []) (by decide +kernel) _ i hi yes
  simp

theorem group_10_0 (h : Nat) (lower : 0≤h) (upper : h<1) : ∀ i<2^9,
    (flagged 10 9 h 50 5).testBit i=true → FiniteCutUpper.fixed 10 50 5 (V 10 ((h <<< 9) ||| i))=true := by
  interval_cases h
  · exact chunk_10_0

end HiddenDegree.CutParallelCoverage
