import HiddenDegree.CriticalOrder8
namespace HiddenDegree.CriticalRankWords
open PolynomialFibers Enumeration.Projected
noncomputable section

theorem agrees {D : Nat} (hd : D≤8) : through D=CriticalOrderGraph.allMasks 8 D := by
  interval_cases D
  · decide +kernel
  · exact direct_1.trans graph_1.symm
  · exact direct_2.trans graph_2.symm
  · exact direct_3.trans graph_3.symm
  · exact direct_4.trans graph_4.symm
  · exact direct_5.trans graph_5.symm
  · exact direct_6.trans graph_6.symm
  · exact direct_7.trans graph_7.symm
  · exact direct_8.trans graph_8.symm

def spectra (D : Nat) : Finset (Finset Nat) := by
  classical
  exact (cappedSpectra D).filter (fun S => ∃ h : Realizable S,minimumDegree S h≤D)

theorem spectra_iff (D) (S) : S∈spectra D ↔ ∃ h : Realizable S,minimumDegree S h≤D := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2,?_⟩
  rintro ⟨r,h⟩
  apply Finset.mem_filter.mpr
  exact ⟨(mem_cappedSpectra ..).mpr ⟨by intro a ha; exact Finset.mem_range.mpr (by have := label_le_minimumDegree r ha; omega),r⟩,r,h⟩

theorem card_thirty_eight : (spectra 8).card=38 := by
  classical
  have inj : Function.Injective supportMask := by
    intro X Y same
    ext a
    rw [← support_bit X a,← support_bit Y a,same]
  have eq : (spectra 8).image supportMask=through 8 := by
    ext B
    constructor
    · rintro h
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp h
      rw [agrees le_rfl,CriticalOrderGraph.polynomial_iff (by decide) le_rfl]
      exact (spectra_iff 8 S).mp hs
    · intro h
      rw [agrees le_rfl] at h
      have one {e : Nat} (he : e≤1) (mem : B∈CriticalOrderGraph.table 8 8 e) :
          B∈(spectra 8).image supportMask := by
        obtain ⟨S,r,bd,eq,_⟩ := CriticalOrderGraph.sound he (by omega) mem
        exact Finset.mem_image.mpr ⟨S,(spectra_iff ..).mpr ⟨r,bd⟩,eq⟩
      exact (Finset.mem_union.mp h).elim (one (by decide : 0≤1)) (one le_rfl)
  rw [←Finset.card_image_of_injective _ inj,eq,direct_8]
  decide +kernel

theorem first_degree {d S} (hd : 0<d) (upper : d≤8) :
    (supportMask S∈through d ∧ supportMask S∉through (d-1)) ↔
    ∃ r : Realizable S,minimumDegree S r=d := by
  rw [agrees upper,agrees (by omega : d-1≤8),
    CriticalOrderGraph.polynomial_iff (by decide) upper,
    CriticalOrderGraph.polynomial_iff (by decide) (by omega : d-1≤8)]
  constructor
  · rintro ⟨⟨r,b⟩,no⟩
    exact ⟨r,by by_contra ne; exact no ⟨r,by omega⟩⟩
  · rintro ⟨r,e⟩
    exact ⟨⟨r,e.le⟩,fun ⟨_,tooSmall⟩ => by omega⟩

theorem all_signed_counts_valid {d r xs} (hp : 0<d) (hd : d≤8)
    (len : xs.length=d-1) (can : canonical r xs) (alt : compatible d xs) :
    ∀ z∈counts d r xs,0≤z ∧ z≤8 := by
  apply all_bounded (D := 8) _ hp hd len can alt
  rw [direct_8]
  exact of_decide_eq_true (by decide +kernel)
end
end HiddenDegree.CriticalRankWords
