import HiddenDegree.ContinuousBranches
import Mathlib.Topology.Order.Rolle
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace HiddenDegree.ContinuousTurns
open ContinuousBranches PolynomialFibers Set Polynomial Filter
noncomputable section

/-- Every interval containing no turning point in its interior is strictly
monotone. Endpoints of the interval need not be regular points. -/
theorem on_gaps {f : ℝ → ℝ} (cont : Continuous f) {xs : List ℝ}
    (complete : ∀ x, IsLocalExtr f x → x∈xs) : OnGaps f xs := by
  intro a b ab none
  apply ContinuousOn.strictMonoOn_of_injOn_Icc' ab.le cont.continuousOn
  intro x hx z hz eq
  have impossible {u v : ℝ} (hu : u∈Icc a b) (hv : v∈Icc a b) (uv : u<v) (same : f u=f v) : False := by
    obtain ⟨t,ht,turn⟩ := exists_isLocalExtr_Ioo uv cont.continuousOn same
    exact none t (complete t turn) ⟨hu.1.trans_lt ht.1,ht.2.trans_le hv.2⟩
  by_contra ne
  exact (lt_or_gt_of_ne ne).elim (fun k => impossible hx hz k eq) (fun k => impossible hz hx k eq.symm)

def turnSet (p : RealPolynomial) : Finset ℝ := by
  classical exact p.val.derivative.roots.toFinset.filter (IsLocalExtr p.val.eval)

theorem mem_turnSet (p : RealPolynomial) (x : ℝ) : x∈turnSet p ↔ IsLocalExtr p.val.eval x := by
  classical
  rw [turnSet,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have nz : p.val.derivative≠0 := fun e =>
    (Nat.ne_of_gt (natDegree_pos_iff_degree_pos.mpr p.property)) (natDegree_eq_zero_of_derivative_eq_zero e)
  rw [Multiset.mem_toFinset,Polynomial.mem_roots nz]
  change p.val.derivative.eval x=0
  simpa only [p.val.deriv] using h.deriv_eq_zero

theorem turns_le_degree (p : RealPolynomial) : (turnSet p).card ≤ p.val.natDegree-1 := by
  classical
  exact (Finset.card_filter_le ..).trans (Multiset.toFinset_card_le _ |>.trans (p.val.derivative.card_roots'.trans p.val.natDegree_derivative_le))

theorem divergent_polynomial (p : RealPolynomial) : DivergentTails p.val.eval := by
  intro B
  let q := p.val.comp (-X)
  have positive : 0<q.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    simpa [q,natDegree_comp] using natDegree_pos_iff_degree_pos.mpr p.property
  obtain ⟨u,right⟩ := eventually_atTop.mp ((p.val.abs_tendsto_atTop_iff.mpr p.property).eventually_ge_atTop B)
  obtain ⟨v,left⟩ := eventually_atTop.mp ((q.abs_tendsto_atTop_iff.mpr positive).eventually_ge_atTop B)
  refine ⟨max u v,fun x hx => ?_⟩
  by_cases pos : 0≤x
  · rw [abs_of_nonneg pos] at hx; exact right x ((le_max_left ..).trans hx)
  · rw [abs_of_neg (lt_of_not_ge pos)] at hx
    simpa [q] using left (-x) ((le_max_right ..).trans hx)

def counts (f : ℝ → ℝ) (y : ℝ) := {x | f x=y}.ncard

/-- Record the actual turning points. For a continuous map with finitely
many local extrema, strict monotonicity on the gaps follows from Rolle's
topological lemma. -/
def costs (S : Finset Nat) : Set Nat := {n | ∃ (f : ℝ → ℝ) (T : Finset ℝ), Continuous f ∧
  DivergentTails f ∧ (∀ x,x∈T ↔ IsLocalExtr f x) ∧ Set.range (counts f)=(S : Set Nat) ∧ T.card=n}

theorem polynomial_cost (p : RealPolynomial) : (turnSet p).card∈costs (spectrum p) := by
  refine ⟨p.val.eval,turnSet p,p.val.continuous,divergent_polynomial p,mem_turnSet p,?_,rfl⟩
  rw [spectrum_as_range]; congr 1; funext y; exact (fiberCount_eq_ncard p y).symm

theorem upper {S : Finset Nat} (h : Realizable S) : sInf (costs S) ≤ minimumDegree S h-1 := by
  obtain ⟨p,hs,hd⟩ := minimumDegree_attained h
  have item := polynomial_cost p; rw [hs] at item
  exact (Nat.sInf_le item).trans ((turns_le_degree p).trans_eq (by rw [hd]))

theorem attained {S : Finset Nat} (h : Realizable S) : sInf (costs S)∈costs S := by
  obtain ⟨p,hs⟩ := h
  exact Nat.sInf_mem ⟨_,hs ▸ polynomial_cost p⟩

end
end HiddenDegree.ContinuousTurns
