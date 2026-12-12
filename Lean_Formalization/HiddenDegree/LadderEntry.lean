import HiddenDegree.LadderEdges
import HiddenDegree.EvenShadow

namespace HiddenDegree.LadderEntry
open Walk LadderHeights EvenShadow PolynomialBounds PolynomialFibers MidpointGraphs

theorem mem_augmented (A : List Nat) (u s : Nat) :
    s∈augmentedSpectrum A u ↔ s=0 ∨ s=1+u ∨ ∃ a∈A,2+a=s := by
  simp only [augmentedSpectrum,actualOddLabels,Finset.mem_insert,Finset.mem_image,
    List.mem_toFinset,List.mem_map]
  grind

/-- The designated positive entry introduces exactly one candidate internal label. -/
theorem translated_augmented (A : List Nat) {u : Nat} (positive : 0<u) (s : Nat) :
    s∈translated (augmentedSpectrum A u) ↔ s∈A ∨ s=u-1 := by
  rw [mem_translated,mem_augmented]
  constructor
  · rintro (impossible | e | ⟨a,ha,e⟩)
    · omega
    · exact Or.inr (by omega)
    · exact Or.inl ((show a=s by omega) ▸ ha)
  · rintro (ha | e)
    · exact Or.inr (Or.inr ⟨s,ha,rfl⟩)
    · exact Or.inr (Or.inl (by omega))

private theorem formals {A : List Nat} {u x : Nat} (pos : 0<u) (ue : u%2=0) :
    2*x∈translated (augmentedSpectrum A u) ↔ 2*x∈A := by
  rw [translated_augmented _ pos]
  have ne : 2*x≠u-1 := by omega
  simp [ne]

theorem translated_edge {A : List Nat} {u x y : Nat} (pos : 0<u) (ue : u%2=0)
    (div : ∀ s∈A,4∣s) (hx : 2*x∈A) (hy : 2*y∈A) :
    x+y∈translated (augmentedSpectrum A u) ↔ x+y∈A := by
  rw [translated_augmented _ pos]
  have := div _ hx
  have := div _ hy
  have ne : x+y≠u-1 := by omega
  simp [ne]

theorem components {A : List Nat} {u : Nat} (pos : 0<u) (ue : u%2=0) (div : ∀ s∈A,4∣s) (x) :
    Reaches (translated (augmentedSpectrum A u)) 0 x ↔ Reaches A 0 x := by
  constructor
  · intro reach
    induction reach with
    | refl f => exact .refl ((formals pos ue).mp f)
    | @step a b path fb ne edge ih =>
      have old := (formals pos ue).mp fb
      have da := div _ ih.formal
      have db := div _ old
      rcases (translated_augmented A pos _).mp edge with h | e
      · exact .step ih old ne h
      · omega
  · exact fun h => h.mono (fun a ha => (translated_augmented A pos a).mpr (Or.inl ha))

theorem internal_eq {A : List Nat} {u : Nat} (real : OddWalkRealizable A) (pos : 0<u)
    (ue : u%2=0) (div : ∀ s∈A,4∣s) (s : Nat) :
    s∈internal (augmentedSpectrum A u) ↔ s∈A := by
  rw [mem_internal]
  constructor
  · rintro ⟨label,x,y,hx,hy,eq⟩
    have ax := div _ ((components pos ue div x).mp hx).formal
    have ay := div _ ((components pos ue div y).mp hy).formal
    rcases (translated_augmented A pos s).mp label with ha | e
    · exact ha
    · omega
  · intro hs
    obtain ⟨x,y,hx,hy,eq⟩ := ((root_component_criterion _).mp real).2 s hs
    exact ⟨(translated_augmented A pos s).mpr (Or.inl hs),x,y,(components pos ue div x).mpr hx,
      (components pos ue div y).mpr hy,eq⟩

theorem forced_entry {A : List Nat} {u w : Nat} (real : OddWalkRealizable A) (pos : 0<u)
    (reach : Reaches A 0 u) (div : ∀ s∈A,4∣s) :
    Viable (augmentedSpectrum A u) w ↔ w=u := by
  constructor
  · intro viable
    have even := div _ reach.formal
    have member : 1+u∈augmentedSpectrum A u := (mem_augmented ..).mpr (Or.inr (Or.inl rfl))
    have eq := (entry_data viable).2.2
    change augmentedSpectrum A u=augmentedSpectrum (internal (augmentedSpectrum A u)) w at eq
    rw [eq] at member
    rcases (mem_augmented ..).mp member with z | e | ⟨s,hs,add⟩
    · omega
    · omega
    · have := div s ((internal_eq real pos (by omega) div s).mp hs)
      omega
  · rintro rfl
    exact (augment_accessible real reach).1

theorem grid_entry {n H} (C : Centers n H) (hn : 0<n) :
    let A := labels C.v n
    let u := C.v n
    let E := augmentedSpectrum A u
    Realizable E ∧ (∀ w,Viable E w ↔ w=u) ∧
      (∀ s,s∈internal E ↔ s∈A) ∧ (∀ x,Reaches (translated E) 0 x ↔ x∈intended C.v n) := by
  have pos := positive_center C (Nat.le_refl n) hn
  have reach := (component C (C.v n)).mpr (mem_intended.mpr ⟨n,Nat.le_refl n,mem_group.mpr (Or.inr (Or.inl rfl))⟩)
  have even := C.multiple n
  have hp : 0<C.v n := by omega
  have ue : C.v n%2=0 := by omega
  have div (s) (hs : s∈labels C.v n) := divisible_label C hs
  exact ⟨(augment_accessible (realizable C) reach).2,fun _ => forced_entry (realizable C) hp reach div,
    internal_eq (realizable C) hp ue div,fun x => (components hp ue div x).trans (component C x)⟩

end HiddenDegree.LadderEntry
