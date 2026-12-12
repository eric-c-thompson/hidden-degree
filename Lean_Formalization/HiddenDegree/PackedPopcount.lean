import HiddenDegree.SpectrumCounts
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace HiddenDegree.Enumeration.Projected
open PolynomialFibers

def pop : Nat → Nat → Nat
  | 0,X => if X.testBit 0 then 1 else 0
  | k+1,X => if X=0 then 0 else
      pop k (X % 2^(2^k)) + pop k (X >>> (2^k))

private theorem sum_bits (k X : Nat) : (addresses k X).card=
    ∑ i∈Finset.range (2^k),if X.testBit i then 1 else 0 := by
  simp [addresses]

theorem pop_correct (k X : Nat) : pop k X=(addresses k X).card := by
  induction k generalizing X with
  | zero =>
    rw [sum_bits]
    simp only [pop,Nat.pow_zero,Finset.sum_range_one]
  | succ k ih =>
    by_cases z : X=0
    · subst X; simp [pop,addresses]
    · rw [pop,if_neg z,ih,ih,sum_bits,sum_bits,sum_bits,Nat.pow_succ,Nat.mul_two,Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have bound := Finset.mem_range.mp hi
        simp [Nat.testBit_mod_two_pow,bound]
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [Nat.testBit_shiftRight]

theorem count_from_certificate {ε M d b : Nat} (he : ε≤1) (init : ε≤M) (pos : 0<d)
    (room : ε+2*(M/2)≤d+1) (dest : 1-ε≤M/2) (look : Nat → Nat → Nat) (word : Nat → Nat)
    (ok : upperCheck d ε M b look word=true) :
    (paritySpectra ε M).card=pop d (look b (1-ε)) :=
  (cardinality_of_checked he init pos room dest look word ok).trans (pop_correct ..).symm

end HiddenDegree.Enumeration.Projected
