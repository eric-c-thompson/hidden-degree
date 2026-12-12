import HiddenDegree.ParallelCount

namespace HiddenDegree.Enumeration.Projected.ParallelCount

/-- Avoid requiring a single power with exponent 33,554,432 in kernel
reduction. Both halves have the address width already used at cap 25. -/
theorem split_sweep (d X : Nat) :
    sweep (d+1) (d+1) X =
      sweep d d (X % 2^(2^d)) + sweep d d (X >>> (2^d)) := by
  rw [sweep_eq_pop,sweep_eq_pop,sweep_eq_pop]
  by_cases h : X=0
  · subst X
    simp [pop_correct,addresses]
  · conv_lhs => rw [pop,if_neg h]

theorem split25 (X : Nat) :
    sweep 25 25 X =
      sweep 24 24 (X % 2^(2^24)) + sweep 24 24 (X >>> (2^24)) :=
  split_sweep 24 X

end HiddenDegree.Enumeration.Projected.ParallelCount
