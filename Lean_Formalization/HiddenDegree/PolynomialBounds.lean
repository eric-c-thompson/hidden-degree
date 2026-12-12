import HiddenDegree.PolynomialSweep
import HiddenDegree.CollapseComparison
import HiddenDegree.CompulsoryCrossings
import HiddenDegree.ExtremalWitnesses

/-! Lower bounds that transfer to polynomial degree by the forward sweep alone. -/
namespace HiddenDegree.PolynomialBounds
open Walk PolynomialSweep PolynomialFibers

def actualOddLabels (A : List Nat) : Finset Nat := (A.map (1 + ·)).toFinset

noncomputable def normalizedOddLabels (S : Finset Nat) : List Nat := S.toList.map (· - 1)

theorem actual_normalized_odd {S : Finset Nat} (hz : 0 ∉ S) :
    actualOddLabels (normalizedOddLabels S) = S := by
  ext n
  simp only [actualOddLabels,normalizedOddLabels,List.mem_toFinset,List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
    have hk0 : k ≠ 0 := fun e => hz (e ▸ hk)
    have eq : 1 + (k - 1) = k := by omega
    simpa only [eq] using hk
  · intro hn
    have hn0 : n ≠ 0 := fun e => hz (e ▸ hn)
    exact ⟨n-1,⟨n,hn,rfl⟩,by omega⟩

theorem odd_polynomial_walk (p : RealPolynomial) (A : List Nat) (hs : spectrum p = actualOddLabels A) :
    ∃ ks, OddAdmissible ks ∧ (∀ n, n ∈ emissions 0 0 ks ↔ n ∈ A) ∧
      1 + length 0 ks ≤ p.val.natDegree := by
  have hz : 0 ∉ spectrum p := by rw [hs]; simp [actualOddLabels]
  have he : ¬ Even p.val.natDegree := fun e => hz ((zero_mem_spectrum_iff_even_degree p).mpr e)
  obtain ⟨ks,ha,hlabels,cost⟩ := polynomial_to_walk p
  simp only [if_neg he] at ha hlabels
  refine ⟨ks,ha,fun n => ?_,cost⟩
  have h := hlabels (1+n)
  rw [emissions_shift,hs] at h
  simpa [actualOddLabels] using h

/-- The compulsory-crossing lower half of Theorem 3.2 for the minimum
degree of every realizable odd spectrum, with the paper's normalization. -/
theorem compulsory_minimumDegree {S : Finset Nat} (hr : Realizable S) (hz : 0 ∉ S) :
    1 + independentWitnessCost (normalizedOddLabels S) ≤ minimumDegree S hr := by
  obtain ⟨p,hs,hd⟩ := minimumDegree_attained hr
  obtain ⟨ks,_,support,cost⟩ := odd_polynomial_walk p (normalizedOddLabels S)
    (hs.trans (actual_normalized_odd hz).symm)
  have bound := compulsory_lower_bound support
  omega

theorem count_five_original_degree_lower (p : RealPolynomial) {q : Nat} (hq : 0 < q)
    (hs : spectrum p = actualOddLabels (FigureTwo.original q)) :
    16*q*q + (if q%2=1 then 16*q else 0) + 11 ≤ p.val.natDegree := by
  obtain ⟨ks,adm,support,cost⟩ := odd_polynomial_walk p _ hs
  rw [← CollapseComparison.old_exact hq]
  have bound : CollapseComparison.minimum _ (CollapseComparison.original_realizable hq)
      ≤ 1 + length 0 ks :=
    Nat.sInf_le (s := CollapseComparison.walkCosts _) ⟨ks,adm,rfl,support⟩
  exact bound.trans cost

theorem degree_lower_odd_witness (p : RealPolynomial)
    (hs : spectrum p = ExtremalWitnesses.oddCounts.toFinset) : 103 ≤ p.val.natDegree := by
  obtain ⟨ks,ha,support,cost⟩ := polynomial_to_walk p
  have hz : 0 ∉ spectrum p := by rw [hs]; decide
  have he : ¬ Even p.val.natDegree := fun e => hz ((zero_mem_spectrum_iff_even_degree p).mpr e)
  simp only [if_neg he,hs,List.mem_toFinset] at ha support
  exact (ExtremalWitnesses.odd_optimal ks ha support).trans cost

theorem degree_lower_even_witness (p : RealPolynomial)
    (hs : spectrum p = ExtremalWitnesses.evenCounts.toFinset) : 108 ≤ p.val.natDegree := by
  obtain ⟨ks,ha,support,cost⟩ := polynomial_to_walk p
  have hz : 0 ∈ spectrum p := by rw [hs]; decide
  have he := (zero_mem_spectrum_iff_even_degree p).mp hz
  simp only [if_pos he,hs,List.mem_toFinset] at ha support
  exact (ExtremalWitnesses.even_optimal ks ha support).trans cost

end HiddenDegree.PolynomialBounds
