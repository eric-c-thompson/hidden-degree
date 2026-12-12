import HiddenDegree.WalkRealizability

/-! Lower bounds for fixed targets by checking a suffix potential. A tag can
retain any finite collection of labels. The inequality holds for all walks. -/
namespace HiddenDegree.TargetPotential
open Walk

universe u

theorem lower {State : Type u} (labels : List Nat) (dest : Nat) (tag : Nat → State → State)
    (empty : State) (cost : Nat → State → Nat)
    (terminal_cost : cost dest (tag (2*dest) empty) = 0)
    (step : ∀ x ∈ formalVertices labels, ∀ y ∈ formalVertices labels,
      x+y ∈ labels → (dest = 0 ∨ 0 < y) → ∀ s,
      cost x (tag (2*x) (tag (x+y) s)) ≤ distance x y + cost y s)
    (x : Nat) (xs : List Nat) (ends : endpoint x xs = dest) (valid : Valid labels x xs)
    (pos : ∀ y ∈ xs, dest = 0 ∨ 0 < y) :
    cost x ((emissions 0 x xs).foldr tag empty) ≤ length x xs := by
  induction xs generalizing x with
  | nil =>
    change x = dest at ends
    subst x
    simp [emissions, length, terminal_cost]
  | cons y ys ih =>
    have rest : Valid labels y ys := fun a ha => valid _ (by simp [emissions, ha])
    have hx := mem_formalVertices.mpr (valid _ (by
      simpa using vertex_emission 0 x (y::ys)))
    have hy := mem_formalVertices.mpr (rest _ (by simpa using vertex_emission 0 y ys))
    have sum : x+y ∈ labels := valid _ (by simp [emissions])
    have next := step x hx y hy sum (pos y (by simp)) ((emissions 0 y ys).foldr tag empty)
    have tail := ih y ends rest (fun z hz => pos z (List.mem_cons_of_mem _ hz))
    simpa only [emissions, Nat.zero_add, List.foldr_cons, length] using
      Nat.le_trans next (Nat.add_le_add_left tail _)

end HiddenDegree.TargetPotential
