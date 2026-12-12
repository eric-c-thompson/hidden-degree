import HiddenDegree.EventSides

namespace HiddenDegree.EventSides
open PolynomialFibers ContinuousTurns Set
open scoped Topology
noncomputable section

/-- An individual nonturning real preimage persists uniquely for every nearby ordinate.
The hypothesis permits a vanishing derivative. -/
theorem continuous_nonturn {f : ℝ → ℝ} (cont : Continuous f) (T : Finset ℝ)
    (turns : ∀ x, x ∈ T ↔ IsLocalExtr f x) (x : ℝ) (nonturn : ¬IsLocalExtr f x) :
    ∃ a b : ℝ, x∈Ioo a b ∧ ∃ δ : ℝ, 0<δ ∧ ∀ y∈Ioo (f x-δ) (f x+δ),
      ∃! t : ℝ,t∈Ioo a b ∧ f t=y := by
  have outside : x∈((T : Set ℝ)ᶜ) := fun h => nonturn ((turns x).mp h)
  have nh := T.finite_toSet.isClosed.isOpen_compl.mem_nhds outside
  obtain ⟨a,b,hx,empty⟩ := mem_nhds_iff_exists_Ioo_subset.mp nh
  have ab := hx.1.trans hx.2
  have mon := on_gaps cont (xs := T.toList)
    (fun t h => Finset.mem_toList.mpr ((turns t).mpr h)) a b ab
    (fun t ht inside => empty inside (Finset.mem_toList.mp ht))
  have A : a∈Icc a b := ⟨le_rfl,ab.le⟩
  have B : b∈Icc a b := ⟨ab.le,le_rfl⟩
  have X : x∈Icc a b := ⟨hx.1.le,hx.2.le⟩
  refine ⟨a,b,hx,?_⟩
  rcases mon with inc | dec
  · let δ := min (f x-f a) (f b-f x)
    have dp : 0<δ := lt_min (sub_pos.mpr (inc A X hx.1)) (sub_pos.mpr (inc X B hx.2))
    refine ⟨δ,dp,?_⟩
    intro y hy
    have lo := min_le_left (f x-f a) (f b-f x)
    have hi := min_le_right (f x-f a) (f b-f x)
    dsimp [δ] at hy
    obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo ab.le cont.continuousOn
      (show y∈Ioo (f a) (f b) from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    exact ⟨t,⟨ht,eq⟩,fun z hz => inc.injOn ⟨hz.1.1.le,hz.1.2.le⟩ ⟨ht.1.le,ht.2.le⟩ (hz.2.trans eq.symm)⟩
  · let δ := min (f a-f x) (f x-f b)
    have dp : 0<δ := lt_min (sub_pos.mpr (dec A X hx.1)) (sub_pos.mpr (dec X B hx.2))
    refine ⟨δ,dp,?_⟩
    intro y hy
    have lo := min_le_left (f a-f x) (f x-f b)
    have hi := min_le_right (f a-f x) (f x-f b)
    dsimp [δ] at hy
    obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo' ab.le cont.continuousOn
      (show y∈Ioo (f b) (f a) from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    exact ⟨t,⟨ht,eq⟩,fun z hz => dec.injOn ⟨hz.1.1.le,hz.1.2.le⟩ ⟨ht.1.le,ht.2.le⟩ (hz.2.trans eq.symm)⟩

theorem unique_near_nonturn (p : RealPolynomial) (x : ℝ) (nonturn : ¬IsLocalExtr p.val.eval x) :
    ∃ a b : ℝ, x∈Ioo a b ∧ ∃ δ : ℝ, 0<δ ∧ ∀ y∈Ioo (p.val.eval x-δ) (p.val.eval x+δ),
      ∃! t : ℝ,t∈Ioo a b ∧ p.val.eval t=y :=
  continuous_nonturn p.val.continuous (turnSet p) (mem_turnSet p) x nonturn

end
end HiddenDegree.EventSides
