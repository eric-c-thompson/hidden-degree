import HiddenDegree.CriticalOrderCensus

namespace HiddenDegree.CriticalRankWords
open PolynomialFibers Enumeration.Projected
noncomputable section

/-- The mathematical support of a signed count list, using exact equality
in the integers. No truncation or reduction modulo a word size is used. -/
def Produces (d : Nat) (S : Finset Nat) : Prop :=
  ∃ r xs, xs.length=d-1 ∧ canonical r xs ∧ compatible d xs ∧
    ∀ a : Nat,a∈S ↔ (a : ℤ)∈counts d r xs

private theorem counts_code_iff {zs : List ℤ} (bound : ∀ z∈zs,0≤z ∧ z≤8) (S : Finset Nat) :
    encodeCounts zs=supportMask S ↔ ∀ a : Nat,a∈S ↔ (a : ℤ)∈zs := by
  have bits (a : Nat) : (encodeCounts zs).testBit a=true ↔ (a : ℤ)∈zs := by
    rw [encoded_bit]
    constructor
    · rintro (⟨z,mem,lo,_,rfl⟩|⟨_,z,mem,bad⟩)
      · rwa [Int.toNat_of_nonneg lo]
      · exact False.elim (bad (bound z mem))
    · intro mem
      exact Or.inl ⟨a,mem,(bound _ mem).1,(bound _ mem).2,Int.toNat_natCast _⟩
  constructor
  · intro eq a
    rw [←support_bit S a,←eq,bits]
  · intro spec
    exact Nat.eq_of_testBit_eq (fun a => Bool.eq_iff_iff.mpr
      ((bits a).trans ((spec a).symm.trans (support_bit S a).symm)))

theorem threshold {D : Nat} (hi : D≤8) (S : Finset Nat) :
    (∃ d,0<d ∧ d≤D ∧ Produces d S) ↔ ∃ h : Realizable S,minimumDegree S h≤D := by
  rw [←comparison hi (agrees hi) S]
  unfold Produces
  constructor
  · rintro ⟨d,pos,le,r,xs,len,can,alt,spec⟩
    exact ⟨d,pos,le,r,xs,len,can,alt,(counts_code_iff
      (all_signed_counts_valid pos (le.trans hi) len can alt) S).mpr spec⟩
  · rintro ⟨d,pos,le,r,xs,len,can,alt,eq⟩
    exact ⟨d,pos,le,r,xs,len,can,alt,(counts_code_iff
      (all_signed_counts_valid pos (le.trans hi) len can alt) S).mp eq⟩

/-- Equality of the two first-occurrence dictionaries, including absent
supports. Quantification is over all finite subsets of the natural numbers. -/
theorem first_occurrence {d : Nat} (pos : 0<d) (hi : d≤8) (S : Finset Nat) :
    (Produces d S ∧ ∀ k,0<k → k<d → ¬Produces k S) ↔
      ∃ h : Realizable S,minimumDegree S h=d := by
  constructor
  · rintro ⟨atD,earlier⟩
    obtain ⟨h,upper⟩ := (threshold hi S).mp ⟨d,pos,le_rfl,atD⟩
    refine ⟨h,le_antisymm upper (Nat.le_of_not_gt ?_)⟩
    intro lower
    obtain ⟨k,hk,le,spec⟩ := (threshold (upper.trans hi) S).mpr ⟨h,le_rfl⟩
    exact earlier k hk (le.trans_lt lower) spec
  · rintro ⟨h,eq⟩
    have no (k : Nat) (hk : 0<k) (lt : k<d) (made : Produces k S) : False := by
      obtain ⟨_,le⟩ := (threshold (lt.le.trans hi) S).mp ⟨k,hk,le_rfl,made⟩
      omega
    obtain ⟨k,hk,le,made⟩ := (threshold hi S).mpr ⟨h,eq.le⟩
    exact ⟨(le.eq_or_lt.resolve_right (fun lt => no k hk lt made)) ▸ made,no⟩

theorem direct_census :
    ∃ T : Finset (Finset Nat),T.card=38 ∧
      ∀ S,S∈T ↔ ∃ d,0<d ∧ d≤8 ∧ Produces d S :=
  ⟨spectra 8,card_thirty_eight,fun S => (spectra_iff 8 S).trans (threshold le_rfl S).symm⟩

end
end HiddenDegree.CriticalRankWords
