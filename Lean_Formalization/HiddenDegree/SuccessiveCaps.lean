import HiddenDegree.SpectrumCounts

namespace HiddenDegree.Enumeration.Projected
open PolynomialFibers

theorem previous_support {S : Finset Nat} (r : Realizable S) {ε M m : Nat} (par : parityOf S=ε)
    (cap : ∀ a∈S,a≤M) (init : ε≤M) (short : peak ε M≤m) : ∀ a∈S,a≤m := by
  let b := minimumDegree S r
  have lim : minimumDegree S r≤2*b+parityOf S := by dsimp [b]; omega
  obtain ⟨B,w,spec⟩ := (within_iff_degree r cap).mpr lim
  rw [par] at w
  have inside := (within_peak init).mpr w
  have initial : ε≤peak ε M := by unfold peak; omega
  exact fun a ha => (legal_mask_bound initial inside a ((spec a).mpr ha)).trans short

/-- A cap above the largest permitted regular count adds no spectra of
that parity. Only the parity attaining the new regular count needs a table. -/
theorem from_previous {ε m b d : Nat} (he : ε≤1) (other : peak (1-ε) (m+1)≤m)
    (previous : extremalDegree m≤d) (cover : Packed.CoversAt ε (m+1) b)
    (bound : 2*b+ε≤d) : extremalDegree (m+1)≤d := by
  apply extremalDegree_le
  intro S r hs
  have cap (a : Nat) (ha : a∈S) : a≤m+1 := by have := Finset.mem_range.mp (hs ha); omega
  by_cases eq : parityOf S=ε
  · exact (Packed.degree_upper S r cap eq cover).trans bound
  · have bit : parityOf S≤1 := by unfold parityOf; split <;> decide
    have par : parityOf S=1-ε := by omega
    have tighter := previous_support r par cap (by omega) other
    exact (minimumDegree_le_extremalDegree r (fun a ha => Finset.mem_range.mpr (by have := tighter a ha; omega))).trans previous

end HiddenDegree.Enumeration.Projected
