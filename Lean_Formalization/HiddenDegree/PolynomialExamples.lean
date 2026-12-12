import HiddenDegree.PolynomialFibers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A quadratic realizes the one-step even walk of Proposition 2.1. -/

namespace HiddenDegree.PolynomialFibers

open Polynomial

noncomputable section

def squarePolynomial : RealPolynomial := ⟨X ^ 2, by simp⟩

theorem square_fiber_neg_one : fiber squarePolynomial (-1) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he := (mem_fiber _ _ _).mp hx
  simp [squarePolynomial] at he
  nlinarith [sq_nonneg x]

theorem square_fiber_zero : fiber squarePolynomial 0 = {0} := by
  ext x
  simp [mem_fiber, squarePolynomial]

theorem square_fiber_one : fiber squarePolynomial 1 = {1, -1} := by
  ext x
  simp only [mem_fiber, squarePolynomial, eval_pow, eval_X, Finset.mem_insert, Finset.mem_singleton]
  simpa only [one_pow] using (sq_eq_sq_iff_eq_or_eq_neg (a := x) (b := (1 : ℝ)))

theorem square_spectrum : spectrum squarePolynomial = {0, 1, 2} := by
  ext n
  rw [mem_spectrum]
  constructor
  · rintro ⟨y, rfl⟩
    have h : fiberCount squarePolynomial y ≤ 2 :=
      (fiberCount_le_degree squarePolynomial y).trans (by simp [squarePolynomial])
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨-1, by simp [fiberCount, square_fiber_neg_one]⟩
    · exact ⟨0, by simp [fiberCount, square_fiber_zero]⟩
    · exact ⟨1, by rw [fiberCount, square_fiber_one, Finset.card_pair (by norm_num)]⟩

theorem minimumDegree_quadratic_spectrum :
    minimumDegree {0, 1, 2} ⟨squarePolynomial, square_spectrum⟩ = 2 := by
  apply le_antisymm
  · simpa [squarePolynomial] using
      minimumDegree_le ⟨squarePolynomial, square_spectrum⟩ squarePolynomial square_spectrum
  · exact label_le_minimumDegree _ (by simp)

end

end HiddenDegree.PolynomialFibers
