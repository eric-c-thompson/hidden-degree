import HiddenDegree.PolynomialFibers
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Distinct fiber counts on the open monotone branches between successive
critical points. Both endpoints of a branch are excluded. A shared endpoint
therefore contributes one actual preimage when the branches are joined. -/

namespace HiddenDegree.CriticalLevels

open PolynomialFibers Set Filter

noncomputable section

def openFiber (p : RealPolynomial) (u v y : ℝ) : Finset ℝ :=
  (fiber p y).filter (fun x => u < x ∧ x < v)

theorem mem_openFiber {p : RealPolynomial} {u v x y : ℝ} :
    x ∈ openFiber p u v y ↔ p.val.eval x = y ∧ u < x ∧ x < v := by
  simp [openFiber, mem_fiber]

theorem card_between_split (s : Finset ℝ) {u x v : ℝ} (hu : u < x) (hv : x < v) :
    (s.filter (fun z => u < z ∧ z < v)).card =
      (s.filter (fun z => u < z ∧ z < x)).card + (if x ∈ s then 1 else 0) +
      (s.filter (fun z => x < z ∧ z < v)).card := by
  classical
  simp only [Finset.card_filter]
  have h : (if x ∈ s then 1 else 0 : Nat) =
      ∑ z ∈ s, (if z = x then 1 else 0 : Nat) := by
    simp
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rcases lt_trichotomy z x with hz | rfl | hz
  · by_cases huz : u < z <;> simp [huz,hz,hz.ne,lt_trans hz hv,not_lt_of_ge hz.le]
  · simp [hu,hv]
  · by_cases hzv : z < v <;> simp [hzv,hz,hz.ne',lt_trans hu hz,not_lt_of_ge hz.le]

theorem openFiber_split (p : RealPolynomial) {u x v : ℝ} (hu : u < x) (hv : x < v)
    (y : ℝ) :
    (openFiber p u v y).card =
      (openFiber p u x y).card + (if p.val.eval x = y then 1 else 0) +
      (openFiber p x v y).card := by
  simpa only [openFiber, mem_fiber] using card_between_split (fiber p y) hu hv

/-- The sign of the polynomial derivative is constant on an interval with no
interior derivative root. This includes stationary inflections among the
possible boundaries. -/
theorem monotone_branch (p : RealPolynomial) (u v : ℝ)
    (hn : ∀ x ∈ Ioo u v, p.val.derivative.eval x ≠ 0) :
    StrictMonoOn p.val.eval (Icc u v) ∨ StrictAntiOn p.val.eval (Icc u v) := by
  by_cases hp : ∀ x ∈ Ioo u v, 0 < p.val.derivative.eval x
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.val.continuousOn
    simpa only [interior_Icc, p.val.deriv] using hp
  · push_neg at hp
    obtain ⟨x,hx,hx'⟩ := hp
    right
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) p.val.continuousOn
    rw [interior_Icc]
    intro z hz
    rw [p.val.deriv]
    by_contra! h
    obtain ⟨w,hw,hw'⟩ :=
      (p.val.derivative.continuousOn (s := Ioo u v)).surjOn_Icc hx hz (show
        0 ∈ Icc (p.val.derivative.eval x) (p.val.derivative.eval z) from ⟨hx',h⟩)
    exact hn w hw hw'

/-- On a strictly monotone open branch, the fiber has zero or one point.
The endpoints may occur at levels also attained on other branches. -/
theorem count_on_branch (p : RealPolynomial) {u v : ℝ} (huv : u < v)
    (hm : StrictMonoOn p.val.eval (Icc u v) ∨ StrictAntiOn p.val.eval (Icc u v))
    (y : ℝ) :
    (openFiber p u v y).card =
      if (p.val.eval u < y ∧ y < p.val.eval v) ∨
         (p.val.eval v < y ∧ y < p.val.eval u) then 1 else 0 := by
  classical
  have hU : u ∈ Icc u v := ⟨le_rfl,huv.le⟩
  have hV : v ∈ Icc u v := ⟨huv.le,le_rfl⟩
  have inj : InjOn p.val.eval (Icc u v) := hm.elim StrictMonoOn.injOn StrictAntiOn.injOn
  split
  next hin =>
    obtain ⟨x,hx,hxy⟩ : y ∈ p.val.eval '' Ioo u v := by
      rcases hin with hin | hin
      · exact intermediate_value_Ioo huv.le p.val.continuousOn hin
      · exact intermediate_value_Ioo' huv.le p.val.continuousOn hin
    apply Finset.card_eq_one.mpr
    refine ⟨x,?_⟩
    ext z
    rw [Finset.mem_singleton,mem_openFiber]
    constructor
    · rintro ⟨hzy,huz,hzv⟩
      exact inj ⟨huz.le,hzv.le⟩ ⟨hx.1.le,hx.2.le⟩ (hzy.trans hxy.symm)
    · rintro rfl
      exact ⟨hxy,hx⟩
  next hout =>
    rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨rfl,hux,hxv⟩ := mem_openFiber.mp hx
    have hX : x ∈ Icc u v := ⟨hux.le,hxv.le⟩
    rcases hm with hm | hm
    · exact hout (Or.inl ⟨hm hU hX hux,hm hX hV hxv⟩)
    · exact hout (Or.inr ⟨hm hX hV hxv,hm hU hX hux⟩)

end
end HiddenDegree.CriticalLevels
