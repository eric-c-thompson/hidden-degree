import HiddenDegree.PolynomialFibers
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! The presence of zero in a spectrum determines the parity of the degree. -/

namespace HiddenDegree.PolynomialFibers

open Polynomial Filter

theorem zero_mem_spectrum_iff_not_surjective (p : RealPolynomial) :
    0 ∈ spectrum p ↔ ¬ Function.Surjective p.val.eval := by
  classical
  rw [mem_spectrum]
  simp only [Function.Surjective, fiberCount, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, mem_fiber, not_forall, not_exists]

private theorem reflected_degree_pos (p : RealPolynomial) : 0 < (p.val.comp (-X)).degree := by
  apply natDegree_pos_iff_degree_pos.mp
  simpa [natDegree_comp] using natDegree_pos_iff_degree_pos.mpr p.property

private theorem left_limit_of_reflected_right (p : RealPolynomial) {l : Filter ℝ}
    (h : Tendsto (p.val.comp (-X)).eval atTop l) : Tendsto p.val.eval atBot l := by
  simpa only [Function.comp_def, eval_comp, eval_neg, eval_X, neg_neg] using
    h.comp (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop)

theorem surjective_of_odd_degree (p : RealPolynomial) (h : Odd p.val.natDegree) :
    Function.Surjective p.val.eval := by
  have hrefl : (p.val.comp (-X)).leadingCoeff = -p.val.leadingCoeff := by
    simp [comp_neg_X_leadingCoeff_eq, h.neg_one_pow]
  rcases le_total 0 p.val.leadingCoeff with hpos | hneg
  · apply p.val.continuous.surjective (p.val.tendsto_atTop_of_leadingCoeff_nonneg p.property hpos)
    apply left_limit_of_reflected_right
    apply tendsto_atBot_of_leadingCoeff_nonpos _ (reflected_degree_pos p)
    simpa only [hrefl, neg_nonpos] using hpos
  · apply p.val.continuous.surjective' _ (p.val.tendsto_atBot_of_leadingCoeff_nonpos p.property hneg)
    apply left_limit_of_reflected_right
    apply tendsto_atTop_of_leadingCoeff_nonneg _ (reflected_degree_pos p)
    simpa only [hrefl, neg_nonneg] using hneg

/-- An even-degree polynomial has either a global minimum or a global maximum. -/
theorem has_extremum_of_even_degree (p : RealPolynomial) (h : Even p.val.natDegree) :
    (∃ z : ℝ, ∀ x, p.val.eval z ≤ p.val.eval x) ∨
    (∃ z : ℝ, ∀ x, p.val.eval x ≤ p.val.eval z) := by
  have hrefl : (p.val.comp (-X)).leadingCoeff = p.val.leadingCoeff := by
    simp [comp_neg_X_leadingCoeff_eq, h.neg_one_pow]
  rcases le_total 0 p.val.leadingCoeff with hpos | hneg
  · left
    apply p.val.continuous.exists_forall_le
    rw [cocompact_eq_atBot_atTop]
    apply Filter.Tendsto.sup
    · apply left_limit_of_reflected_right
      exact (p.val.comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg (reflected_degree_pos p)
        (hrefl.symm ▸ hpos)
    · exact p.val.tendsto_atTop_of_leadingCoeff_nonneg p.property hpos
  · right
    apply p.val.continuous.exists_forall_ge
    rw [cocompact_eq_atBot_atTop]
    apply Filter.Tendsto.sup
    · apply left_limit_of_reflected_right
      exact (p.val.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos (reflected_degree_pos p)
        (hrefl.symm ▸ hneg)
    · exact p.val.tendsto_atBot_of_leadingCoeff_nonpos p.property hneg

theorem not_surjective_of_even_degree (p : RealPolynomial) (h : Even p.val.natDegree) :
    ¬ Function.Surjective p.val.eval := by
  intro hs
  rcases has_extremum_of_even_degree p h with ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨x, hx⟩ := hs (p.val.eval z - 1)
    change p.val.eval x = p.val.eval z - 1 at hx
    have hbad := hz x
    rw [hx] at hbad
    exact (not_le_of_gt (sub_lt_self _ zero_lt_one)) hbad
  · obtain ⟨x, hx⟩ := hs (p.val.eval z + 1)
    change p.val.eval x = p.val.eval z + 1 at hx
    have hbad := hz x
    rw [hx] at hbad
    exact (not_le_of_gt (lt_add_one _)) hbad

theorem zero_mem_spectrum_iff_even_degree (p : RealPolynomial) :
    0 ∈ spectrum p ↔ Even p.val.natDegree := by
  rw [zero_mem_spectrum_iff_not_surjective]
  constructor
  · intro h
    by_contra heven
    exact h (surjective_of_odd_degree p (Nat.not_even_iff_odd.mp heven))
  · exact not_surjective_of_even_degree p

theorem zero_mem_iff_even_minimumDegree {S : Finset ℕ} (h : Realizable S) :
    0 ∈ S ↔ Even (minimumDegree S h) := by
  obtain ⟨p, hp, hd⟩ := minimumDegree_attained h
  rw [← hd, ← hp]
  exact zero_mem_spectrum_iff_even_degree p

theorem tails_of_nonnegative_leadingCoeff (p : RealPolynomial) (hs : 0 ≤ p.val.leadingCoeff) :
    Tendsto p.val.eval atTop atTop ∧
    Tendsto p.val.eval atBot (if Even p.val.natDegree then atTop else atBot) := by
  refine ⟨p.val.tendsto_atTop_of_leadingCoeff_nonneg p.property hs, ?_⟩
  apply left_limit_of_reflected_right
  by_cases he : Even p.val.natDegree
  · rw [if_pos he]
    apply tendsto_atTop_of_leadingCoeff_nonneg _ (reflected_degree_pos p)
    simpa [comp_neg_X_leadingCoeff_eq,he.neg_one_pow] using hs
  · rw [if_neg he]
    apply tendsto_atBot_of_leadingCoeff_nonpos _ (reflected_degree_pos p)
    simpa [comp_neg_X_leadingCoeff_eq,(Nat.not_even_iff_odd.mp he).neg_one_pow] using hs

end HiddenDegree.PolynomialFibers
