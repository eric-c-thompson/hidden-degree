import HiddenDegree.CriticalLevels
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Polynomial part of the gap construction for alternating critical values.
The derivative is monic and its full multiset of real roots is prescribed
by the partial sums of the input gaps, including points that coincide. -/
namespace HiddenDegree.CriticalGapPolynomial
open Polynomial Finset PolynomialFibers Set
noncomputable section

def node {n : Nat} (g : Fin n → ℝ) (j : Fin (n+1)) : ℝ :=
  ∑ i : Fin n, if i.val < j.val then g i else 0

theorem node_succ {n : Nat} (g : Fin n → ℝ) (i : Fin n) :
    node g i.succ = node g i.castSucc + g i := by
  classical
  have term (j : Fin n) :
      (if j.val < i.val+1 then g j else 0) =
      (if j.val < i.val then g j else 0) + (if j = i then g i else 0) := by
    by_cases eq : j = i
    · subst j; simp
    · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
      by_cases h : j.val < i.val
      · simp [eq,h,show j.val < i.val+1 by omega]
      · simp [eq,h,show ¬ j.val < i.val+1 by omega]
  simp only [node,Fin.val_succ,Fin.coe_castSucc,term,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

theorem node_monotone {n : Nat} {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i) : Monotone (node g) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro i _
  have h : a.val ≤ b.val := hab
  split_ifs <;> first | exact le_rfl | exact hg _ | omega

def criticalFactor {n : Nat} (g : Fin n → ℝ) : ℝ[X] :=
  ∏ j : Fin (n+1), (X - C (node g j))

theorem criticalFactor_monic {n : Nat} (g : Fin n → ℝ) : (criticalFactor g).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem criticalFactor_degree {n : Nat} (g : Fin n → ℝ) : (criticalFactor g).natDegree = n+1 := by
  rw [criticalFactor,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp

def primitive (k : Nat) (q : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ range k, monomial (i+1) (q.coeff i / (i+1 : ℝ))

theorem derivative_primitive (k : Nat) (q : ℝ[X]) (hq : q.natDegree < k) :
    (primitive k q).derivative = q := by
  rw [primitive,map_sum]
  calc
    _ = ∑ i ∈ range k, monomial i (q.coeff i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]
    _ = q := (q.as_sum_range' k hq).symm

def gapPolynomial {n : Nat} (g : Fin n → ℝ) := primitive (n+2) (criticalFactor g)

theorem gapPolynomial_derivative {n : Nat} (g : Fin n → ℝ) :
    (gapPolynomial g).derivative = criticalFactor g := by
  apply derivative_primitive
  rw [criticalFactor_degree]; omega

theorem gapPolynomial_degree {n : Nat} (g : Fin n → ℝ) :
    (gapPolynomial g).natDegree = n+2 := by
  have pos : 0 < (gapPolynomial g).natDegree := by
    by_contra! h
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have z : (gapPolynomial g).derivative = 0 := by rw [eq,derivative_C]
    rw [gapPolynomial_derivative] at z
    exact (criticalFactor_monic g).ne_zero z
  have h := degree_derivative_eq _ pos
  rw [gapPolynomial_derivative,degree_eq_natDegree (criticalFactor_monic g).ne_zero,
    criticalFactor_degree] at h
  have heq : n+1 = (gapPolynomial g).natDegree-1 := by exact_mod_cast h
  omega

theorem gapPolynomial_critical_iff {n : Nat} (g : Fin n → ℝ) (z : ℝ) :
    (gapPolynomial g).derivative.eval z = 0 ↔ ∃ j, z = node g j := by
  rw [gapPolynomial_derivative,criticalFactor]
  simp [eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

def valueGap {n : Nat} (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  |(gapPolynomial g).eval (node g i.succ) - (gapPolynomial g).eval (node g i.castSucc)|

theorem valueGap_eq_zero_iff {n : Nat} {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i) (i : Fin n) :
    valueGap g i = 0 ↔ g i = 0 := by
  constructor
  · intro h
    by_contra hn
    have positive : 0 < g i := lt_of_le_of_ne (hg i) (Ne.symm hn)
    have lt : node g i.castSucc < node g i.succ := by rw [node_succ]; linarith
    let p : RealPolynomial := ⟨gapPolynomial g, natDegree_pos_iff_degree_pos.mp (by rw [gapPolynomial_degree]; omega)⟩
    have mono := CriticalLevels.monotone_branch p (node g i.castSucc) (node g i.succ) (by
      intro x hx hz
      obtain ⟨j,rfl⟩ := (gapPolynomial_critical_iff g x).mp hz
      by_cases hj : j ≤ i.castSucc
      · exact (not_lt_of_ge (node_monotone hg hj)) hx.1
      · have hle : i.succ ≤ j := by
          change i.val+1 ≤ j.val
          change ¬ j.val ≤ i.val at hj
          omega
        exact (not_lt_of_ge (node_monotone hg hle)) hx.2)
    have inj := mono.elim StrictMonoOn.injOn StrictAntiOn.injOn
    have eq : p.val.eval (node g i.succ) = p.val.eval (node g i.castSucc) := sub_eq_zero.mp (abs_eq_zero.mp h)
    exact lt.ne (inj ⟨le_rfl,lt.le⟩ ⟨lt.le,le_rfl⟩ eq.symm)
  · intro h
    simp [valueGap,node_succ,h]

theorem continuous_node {n : Nat} (j : Fin (n+1)) : Continuous (fun g : Fin n → ℝ => node g j) := by
  unfold node
  apply continuous_finset_sum
  intro i _
  by_cases h : i.val < j.val
  · simp only [if_pos h]; exact continuous_apply i
  · simp only [if_neg h]; exact continuous_const

private theorem continuous_factor_coeff {n : Nat} (s : Finset (Fin (n+1))) (k : Nat) :
    Continuous (fun g : Fin n → ℝ => (∏ j ∈ s, (X - C (node g j))).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,coeff_mul]
    apply continuous_finset_sum
    intro m _
    apply Continuous.mul _ (ih _)
    by_cases h : m.1 = 0
    · simpa only [coeff_sub,h,coeff_C_zero,coeff_X_zero,zero_sub] using (continuous_node i).neg
    · simp only [coeff_sub,coeff_C,if_neg h,sub_zero]
      exact continuous_const

theorem continuous_node_value {n : Nat} (j : Fin (n+1)) :
    Continuous (fun g : Fin n → ℝ => (gapPolynomial g).eval (node g j)) := by
  simp only [gapPolynomial,primitive,eval_finset_sum,eval_monomial]
  exact continuous_finset_sum _ (fun k _ =>
    ((continuous_factor_coeff Finset.univ k).div_const _).mul ((continuous_node j).pow _))

theorem continuous_valueGap {n : Nat} (i : Fin n) : Continuous (fun g : Fin n → ℝ => valueGap g i) :=
  ((continuous_node_value i.succ).sub (continuous_node_value i.castSucc)).abs


end
end HiddenDegree.CriticalGapPolynomial
