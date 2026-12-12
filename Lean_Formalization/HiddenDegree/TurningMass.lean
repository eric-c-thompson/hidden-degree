import HiddenDegree.LocalFiberTriple
import HiddenDegree.CriticalJumps

namespace HiddenDegree.EventSides
open PolynomialFibers CriticalLevels Walk Polynomial
noncomputable section

theorem turn_mass (p : RealPolynomial) (c : ℝ) :
    (minima p c).card+(maxima p c).card≤(criticalPreimages p c).card := by
  classical
  have dis : Disjoint (minima p c) (maxima p c) := by
    apply Finset.disjoint_left.mpr
    intro x low high
    exact exclusive p x ⟨(Finset.mem_filter.mp low).2,(Finset.mem_filter.mp high).2⟩
  rw [←Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro x hx
  have h : x∈fiber p c ∧ IsLocalExtr p.val.eval x := by
    rcases Finset.mem_union.mp hx with low|high
    · obtain ⟨mem,h⟩ := Finset.mem_filter.mp low
      exact ⟨mem,Or.inl h⟩
    · obtain ⟨mem,h⟩ := Finset.mem_filter.mp high
      exact ⟨mem,Or.inr h⟩
  exact mem_criticalPreimages.mpr ⟨by simpa only [p.val.deriv] using h.2.deriv_eq_zero,(mem_fiber ..).mp h.1⟩

theorem turn_mass_with_multiplicity (p : RealPolynomial) (c : ℝ) :
    (minima p c).card+(maxima p c).card≤
      (p.val.derivative.roots.filter (fun x => p.val.eval x=c)).card := by
  classical
  apply (turn_mass p c).trans
  simpa only [criticalPreimages,Multiset.toFinset_filter] using
    Multiset.toFinset_card_le (p.val.derivative.roots.filter (fun x => p.val.eval x=c))

theorem summed_turn_charge (p : RealPolynomial) (levels : Finset ℝ) :
    (∑ c∈levels,distance (minima p c).card (maxima p c).card) ≤
      (∑ c∈levels,((minima p c).card+(maxima p c).card)) ∧
    1+(∑ c∈levels,((minima p c).card+(maxima p c).card))≤p.val.natDegree := by
  have pos := natDegree_pos_iff_degree_pos.mpr p.property
  have total := (Finset.sum_le_sum (s := levels) (fun c _ => turn_mass p c)).trans
    (total_critical_mass_le p levels)
  exact ⟨Finset.sum_le_sum (fun c _ => by unfold distance; omega),by omega⟩

end
end HiddenDegree.EventSides
