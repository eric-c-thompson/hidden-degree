import HiddenDegree.FigureTwo
import HiddenDegree.WalkRealizability
import HiddenDegree.WalkLowerBound

/-! Panel (a), exact minimum among all admissible odd walks at q = 8.
The proof sums the sixteen spoke obligations and charges the two directions
of the private pendant separately. -/
namespace HiddenDegree.FigureTwo
open Walk

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def spokes : List Nat := (oddNumbers 16).map (8 * ·)

/-- The two extra tags record entry into, and departure from, height five. -/
private def tag (x y : Nat) : Nat :=
  if y = 5 ∧ x ≠ 5 then 1000 else if x = 5 ∧ y ≠ 5 then 1001 else x + y

private def price (a : Nat) : Nat :=
  if a = 1000 ∨ a = 1001 then 5
  else if a ∈ spokes then if a ≤ 128 then a else 256 - a
  else 0

private theorem checkOn {p : Nat → Prop} [DecidablePred p] (v : List Nat)
    (hc : v.all (fun x => decide (p x)) = true) :
    ∀ x ∈ v, p x :=
  fun x hx => of_decide_eq_true (List.all_eq_true.mp hc x hx)

private theorem checkPairs {p : Nat → Nat → Prop} [DecidableRel p] (v : List Nat)
    (hc : v.all (fun x => v.all (fun y => decide (p x y))) = true) :
    ∀ x ∈ v, ∀ y ∈ v, p x y :=
  fun x hx => checkOn _ (List.all_eq_true.mp hc x hx)

theorem before_lower_bound (ks : List Nat) (closedWalk : OddAdmissible ks)
    (labels : ∀ n, n ∈ emissions 0 0 ks ↔ n ∈ original 8) :
    1034 ≤ length 0 ks := by
  have path := walk_vertices_reachable ks
    (show Reaches (original 8) 0 0 from .refl (by decide)) (fun n => (labels n).mp)
  have inCore (x : Nat) (hx : x ∈ 0 :: ks) : x ∈ core 8 :=
    (original_root_component _).mp (path _ hx)
  have privatePair : ∀ x ∈ core 8, ∀ y ∈ core 8, x + y = 5 → x = 5 ∨ y = 5 :=
    checkPairs _ (by decide)
  have visit : 5 ∈ 0 :: ks := by
    obtain ⟨x,hx,y,hy,he⟩ := emission_representation 0 ks ((labels 5).mpr (by decide))
    rcases privatePair x (inCore x hx) y (inCore y hy) he with rfl | rfl
    · exact hx
    · exact hy
  let required := 1000 :: 1001 :: spokes
  have coverage : ∀ a ∈ required, a ∈ tags tag 0 ks := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact entered (by decide : 0 ≠ 5) visit (fun x hx => by simp [tag, hx])
    rcases List.mem_cons.mp ha with rfl | hspoke
    · have hend : endpoint 0 ks ≠ 5 := by rw [show endpoint 0 ks = 0 from closedWalk]; decide
      exact departed hend visit (fun x hx => by simp [tag, hx])
    have inOriginal : ∀ n ∈ spokes, n ∈ original 8 := checkOn _ (by decide)
    have noDouble : ∀ x ∈ core 8, 2 * x ∉ spokes := checkOn _ (by decide)
    have sumTagged : ∀ x ∈ core 8, ∀ y ∈ core 8, x + y ∈ spokes → tag x y = x + y :=
      checkPairs _ (by decide)
    apply tags_of_emission 0 ks ((labels a).mpr (inOriginal _ hspoke))
    · intro x hx he
      exact noDouble x (inCore x hx) (he ▸ hspoke)
    · intro x hx y hy he
      subst a
      exact sumTagged _ (inCore _ hx) _ (inCore _ hy) hspoke
  have prices : ∀ x ∈ core 8, ∀ y ∈ core 8,
      x + y ∈ original 8 → price (tag x y) ≤ distance x y := checkPairs _ (by decide)
  have weighted := cover_lower_bound tag price 0 ks required (by decide) coverage
    (fun x y hxy => by
      obtain ⟨hx,hy,ha⟩ := step_data 0 ks hxy
      exact prices x (inCore x hx) y (inCore y hy) ((labels _).mp ha))
  have total : bill price required = 1034 := by decide
  rwa [total] at weighted

/-- Both minimality and attainment, at the walk level. -/
theorem before_exact_minimum :
    (∃ ks, OddAdmissible ks ∧ (∀ n, n ∈ emissions 0 0 ks ↔ n ∈ original 8) ∧
      1 + length 0 ks = 1035) ∧
    (∀ ks, OddAdmissible ks → (∀ n, n ∈ emissions 0 0 ks ↔ n ∈ original 8) →
      1035 ≤ 1 + length 0 ks) := by
  refine ⟨⟨before,before_walk.1,before_walk.2.2,before_walk.2.1⟩, ?_⟩
  intro ks he ha
  have := before_lower_bound ks he ha
  omega

end HiddenDegree.FigureTwo
