import HiddenDegree.TargetPotential

/-! The additional even target in the supplementary archive. -/
namespace HiddenDegree.EvenTarget62
open Walk

def counts : List Nat := [0,2,5,6,7,10,12,13,18,20]
def tour : List Nat := [5,1,6,1,9,3,10,3,9,1]

private abbrev Flags := Bool × Bool × Bool
private def emptyFlags : Flags := (false,false,false)
private def tag (a : Nat) (s : Flags) : Flags :=
  (a == 5 || s.1, a == 7 || s.2.1, a == 20 || s.2.2)

private def weights : Nat → List Nat
  | 0 => [100, 9, 11, 19, 31, 51, 41, 61]
  | 1 => [0, 100, 10, 100, 42, 100, 52, 100]
  | 3 => [14, 100, 24, 100, 28, 100, 38, 100]
  | 5 => [4, 100, 14, 100, 46, 100, 56, 100]
  | 6 => [100, 100, 5, 100, 100, 100, 47, 100]
  | 9 => [8, 100, 18, 100, 34, 100, 44, 100]
  | 10 => [100, 100, 100, 100, 21, 100, 31, 100]
  | _ => []

private def cost (a : Nat) (s : Flags) :=
  (weights a)[s.1.toNat + 2*s.2.1.toNat + 4*s.2.2.toNat]?.getD 0

private theorem flags (xs : List Nat) :
    xs.foldr tag emptyFlags = (xs.contains 5, xs.contains 7, xs.contains 20) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, ih, tag, List.contains_cons]
    simp [BEq.comm]

private def allFlags : List Flags :=
  [false,true].flatMap fun a => [false,true].flatMap fun b => [false,true].map fun c => (a,b,c)

private theorem present (s : Flags) : s ∈ allFlags := by
  rcases s with ⟨_|_, _|_, _|_⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem steps : (formalVertices counts).all (fun x => (formalVertices counts).all
    (fun y => allFlags.all (fun s => decide (x+y∈counts → 0<y →
      cost x (tag (2*x) (tag (x+y) s)) ≤ distance x y + cost y s)))) = true := by
  decide +kernel

theorem optimal_walk (xs : List Nat) (h : EvenAdmissible xs)
    (full : ∀ a, a ∈ emissions 0 0 xs ↔ a ∈ counts) : 61 ≤ length 0 xs := by
  have valid : Valid counts 0 xs := fun a ha => (full a).mp ha
  have cert := TargetPotential.lower counts 1 tag emptyFlags cost (by decide)
    (fun x hx y hy hs hp s => (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp steps x hx) y hy) s (present s))) hs (by omega))
    0 xs h.1 valid (fun y hy => Or.inr (h.2 y hy))
  have hit (n : Nat) (hn : n∈counts) : (emissions 0 0 xs).contains n = true :=
    List.contains_iff_mem.mpr ((full n).mpr hn)
  rw [flags, hit 5 (by decide), hit 7 (by decide), hit 20 (by decide)] at cert
  exact cert


theorem tour_realizes : EvenAdmissible tour ∧
    (∀ a, a∈emissions 0 0 tour ↔ a∈counts) ∧ length 0 tour = 61 := by
  have pos : tour.all (fun x => decide (0<x))=true := by decide
  exact ⟨⟨rfl,fun x h => of_decide_eq_true (List.all_eq_true.mp pos x h)⟩,
    sameSupport_iff.mp (by decide), by decide⟩

end HiddenDegree.EvenTarget62
