import HiddenDegree.CompulsoryEntryTravel
import HiddenDegree.Dilation

/-! The positive signed-defect example at entry 4t, including t = 1. -/
namespace HiddenDegree.FourEntryFamily
open Walk EvenShadow LadderEntry CompulsoryEntryTravel PolynomialBounds PolynomialFibers

def A (t : Nat) : List Nat := [0,4*t,5*t,8*t,10*t,11*t,16*t,18*t]
def V (t : Nat) : List Nat := [0,2*t,4*t,5*t,8*t,9*t]
def visit (t : Nat) : List Nat := [5*t,0,8*t,2*t,9*t,2*t,8*t,0]

theorem odd_support (t : Nat) (a : Nat) : a∈emissions 0 0 (visit t) ↔ a∈A t := by
  simp [visit,A,emissions]
  omega

theorem odd_real (t : Nat) : OddWalkRealizable (A t) :=
  ⟨visit t,rfl,odd_support t⟩

theorem formal {t x : Nat} (odd : t%2=1) : 2*x∈A t ↔ x∈V t := by
  simp [A,V]
  omega

theorem component {t x : Nat} (odd : t%2=1) : Reaches (A t) 0 x ↔ x∈V t := by
  refine ⟨fun h => (formal odd).mp h.formal,?_⟩
  intro hx
  have v (y) (h : y∈0::visit t) : Reaches (A t) 0 y :=
    walk_vertices_reachable (visit t) (.refl (by simp [A])) (fun a => (odd_support t a).mp) y h
  by_cases eq : x=4*t
  · subst x
    exact .step (v 0 (by simp)) ((formal odd).mpr (by simp [V])) (by omega)
      (by simp [A])
  · apply v
    simp [V] at hx
    simp [visit]
    omega

theorem edges {t x y : Nat} (odd : t%2=1) (hx : Reaches (A t) 0 x) (hy : Reaches (A t) 0 y)
    (ordered : x<y) : x+y∈A t ↔
      (x=0 ∧ (y=4*t ∨ y=5*t ∨ y=8*t)) ∨ (x=2*t ∧ (y=8*t ∨ y=9*t)) := by
  have a := (component odd).mp hx
  have b := (component odd).mp hy
  simp [V] at a b
  simp [A]
  omega

theorem no_new_sum {t x y : Nat} (odd : t%2=1) (hx : 2*x∈A t) (hy : 2*y∈A t) :
    x+y≠4*t-1 := by
  have a := (formal odd).mp hx
  have b := (formal odd).mp hy
  simp [V] at a b
  omega

theorem fresh {t : Nat} (odd : t%2=1) : ∀ a∈A t, 2+a≠1+4*t := by
  intro a h
  simp [A] at h
  omega

theorem unchanged {t : Nat} (odd : t%2=1) : Unchanged (A t) (augmentedSpectrum (A t) (4*t)) := by
  let E := augmentedSpectrum (A t) (4*t)
  have pos : 0<4*t := by omega
  have form (x) : 2*x∈translated E ↔ 2*x∈A t := by
    rw [translated_augmented _ pos]
    exact or_iff_left (by omega)
  have adj (x y) (hx : 2*x∈A t) (hy : 2*y∈A t) : x+y∈translated E ↔ x+y∈A t := by
    rw [translated_augmented _ pos]
    exact or_iff_left (no_new_sum odd hx hy)
  constructor
  · intro x
    constructor
    · intro h
      induction h with
      | refl hz => exact .refl ((form _).mp hz)
      | step p f ne e ih =>
        have fb := (form _).mp f
        exact .step ih fb ne ((adj _ _ ih.formal fb).mp e)
    · intro h
      induction h with
      | refl hz => exact .refl ((form _).mpr hz)
      | step p f ne e ih => exact .step ih ((form _).mpr f) ne ((adj _ _ p.formal f).mpr e)
  · exact fun x y hx hy _ => adj x y hx.formal hy.formal

theorem forced {t w : Nat} (odd : t%2=1) :
    Viable (augmentedSpectrum (A t) (4*t)) w ↔ w=4*t := by
  constructor
  · intro v
    have eq := (entry_data v).2.2
    have label : 1+4*t∈augmentedSpectrum (A t) (4*t) := (mem_augmented ..).mpr (Or.inr (Or.inl rfl))
    rw [eq] at label
    rcases (mem_augmented ..).mp label with no | yes | ⟨a,ha,e⟩
    · omega
    · omega
    · exact (fresh odd a ((internal_labels (odd_real t) (unchanged odd) a).mp ha) e).elim
  · rintro rfl
    exact (augment_accessible (odd_real t) ((component odd).mpr (by simp [V]))).1

end HiddenDegree.FourEntryFamily
