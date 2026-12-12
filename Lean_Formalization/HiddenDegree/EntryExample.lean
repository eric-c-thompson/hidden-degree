import HiddenDegree.LadderEntry
import HiddenDegree.PositiveDefect

/-! A positive defect with an internally available new label, as in
Remark 6.1. Two different entries realize the same even spectrum. -/
namespace HiddenDegree.EntryExample
open Walk EvenShadow PolynomialBounds PolynomialFibers PolynomialConsequences ExtremalWitnesses

/-- The cap on the augmented spectrum is exactly one more than the
largest original fiber cardinality, for every accessible entry. -/
theorem augmented_peak {B : List Nat} {u : Nat} (reach : Reaches B 0 u) :
    (augmentedSpectrum B u).sup id=(actualOddLabels B).sup id+1 := by
  let E := augmentedSpectrum B u
  let S := actualOddLabels B
  have peak (a : Nat) (ha : a∈S) : a≤S.sup id := Finset.le_sup (f := id) ha
  have shift (a : Nat) (ha : a∈S) : 1+a≤E.sup id :=
    Finset.le_sup (f := id) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))
  have entry : 1+2*u∈S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,reach.formal,rfl⟩)
  have positive := shift _ entry
  change E.sup id=S.sup id+1
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have := peak _ entry; dsimp; omega
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    have := peak s hs; dsimp; omega
  · have bound : S.sup id≤E.sup id-1 := Finset.sup_le (fun s hs => by have := shift s hs; dsimp; omega)
    omega

def A : List Nat := [0,1,2,4,5,8]
def counts : List Nat := [0,2,3,4,5,6,7,10]

private def table : Nat → List Nat
  | 0 => [11,11,11,3,11,5,11,5,11,11,11,9,11,9,11,11]
  | 1 => [0,11,2,11,4,11,4,11,11,11,8,11,10,11,8,11]
  | 2 => [11,11,1,11,3,11,3,11,11,11,7,11,7,11,9,11]
  | 3 => [11,11,11,11,2,11,2,11,11,11,11,11,8,11,8,11]
  | 5 => [11,11,11,11,4,11,6,11,11,11,4,11,6,11,6,11]
  | _ => []

private theorem odd : OddWalkRealizable A := ⟨[1,4,0],rfl,sameSupport_iff.mp (by decide)⟩
private theorem root : Reaches A 0 0 := .refl (by decide)
private theorem reached : Reaches A 0 4 := .step root (by decide) (by decide) (by decide)
private theorem count_eq : augmentedSpectrum A 4 = counts.toFinset := by decide

theorem original_degree : minimumDegree (actualOddLabels A) (odd_spectrum_realizable odd)=9 := by
  have low := label_le_minimumDegree (odd_spectrum_realizable odd) (show 9∈actualOddLabels A by decide)
  apply le_antisymm _ low
  rw [odd_minimum_degree odd]
  exact Nat.sInf_le (s := CollapseComparison.walkCosts A) ⟨[1,4,0],rfl,rfl,sameSupport_iff.mp (by decide)⟩

private theorem even_adm : EvenAdmissible [3,2,5,1] := by
  refine ⟨rfl,?_⟩; intro k hk; simp at hk; omega

theorem alternative_entry : Viable (augmentedSpectrum A 4) 2 :=
  ⟨[2,5,1],even_adm,by decide⟩

theorem augmented_degree : minimumDegree (augmentedSpectrum A 4) (augment_accessible odd reached).2=12 := by
  let E := augmentedSpectrum A 4
  let real := (augment_accessible odd reached).2
  obtain ⟨p,deg,spec⟩ := WalkRealization.walk_to_polynomial true [3,2,5,1] even_adm
  have hit : spectrum p=E := spec.trans (by decide)
  have up := (minimumDegree_le real p hit).trans_eq deg
  have down : evenCertificate counts 0 3 6 7 11 table=true := by decide
  obtain ⟨ks,adm,support,bd⟩ := PolynomialSweep.minimumDegree_walk real
  have zero : 0∈augmentedSpectrum A 4 := by decide
  simp only [if_pos zero] at adm support
  have lower := evenCertificate_sound down adm (fun a => (support a).trans (by rw [count_eq,List.mem_toFinset]))
  have upper : minimumDegree E real≤12 := up
  exact le_antisymm upper (show 12 ≤ minimumDegree (augmentedSpectrum A 4) real by omega)

theorem internal_new : 3∉A ∧ 3∈internal (augmentedSpectrum A 4) := by
  have inc (a) (ha : a∈A) := (LadderEntry.translated_augmented A (by decide : 0<4) a).mpr (Or.inl ha)
  have one : Reaches A 0 1 := .step root (by decide) (by decide) (by decide)
  have two : Reaches A 0 2 := .step root (by decide) (by decide) (by decide)
  exact ⟨by decide,mem_internal.mpr ⟨mem_translated.mpr (by decide),1,2,one.mono inc,two.mono inc,rfl⟩⟩

theorem positive_with_alternatives :
    PositiveDefect.defect odd reached=2 ∧ Viable (augmentedSpectrum A 4) 4 ∧
      Viable (augmentedSpectrum A 4) 2 ∧ 3∉A ∧ 3∈internal (augmentedSpectrum A 4) := by
  refine ⟨?_,(augment_accessible odd reached).1,alternative_entry,internal_new⟩
  simp [PositiveDefect.defect,original_degree,augmented_degree]

end HiddenDegree.EntryExample
