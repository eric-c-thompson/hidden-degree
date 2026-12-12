import HiddenDegree.PolynomialFibers

namespace HiddenDegree.PolynomialFibers
noncomputable section

theorem positive_count_in_spectrum (p : RealPolynomial) : ∃ n∈spectrum p, 0<n := by
  let y := p.val.eval 0
  exact ⟨fiberCount p y,(mem_spectrum ..).mpr ⟨y,rfl⟩,
    Finset.card_pos.mpr ⟨0,(mem_fiber ..).mpr rfl⟩⟩

theorem capped_zero_empty : cappedSpectra 0=∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro S h
  obtain ⟨sub,p,rfl⟩ := (mem_cappedSpectra ..).mp h
  obtain ⟨n,hn,pos⟩ := positive_count_in_spectrum p
  have := Finset.mem_range.mp (sub hn)
  omega

/-- The value at zero is the empty supremum in the natural numbers. -/
theorem extremalDegree_zero : extremalDegree 0=0 := by
  apply Nat.eq_zero_of_le_zero
  apply extremalDegree_le
  intro S r cap
  have h := (mem_cappedSpectra 0 S).mpr ⟨cap,r⟩
  rw [capped_zero_empty] at h
  exact False.elim (Finset.notMem_empty _ h)

end
end HiddenDegree.PolynomialFibers
