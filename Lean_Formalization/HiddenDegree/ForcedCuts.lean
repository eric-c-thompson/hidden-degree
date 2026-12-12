import HiddenDegree.CutMultiplicity

namespace HiddenDegree.Walk

theorem smallest_witness_interval {A : List Nat} (real : OddWalkRealizable A) {a x y : Nat}
    (ha : a∈A) (hx : Reaches A 0 x) (hy : Reaches A 0 y) (order : x ≤ y) (sum : x+y=a) :
    x ≤ witnessLeft A a ∧ witnessRight A a ≤ y := by
  obtain ⟨_,_,lr,add,cost⟩ := shortest_witness_endpoints real ha
  have lower := witnessCost_le hx hy
  rw [sum] at lower
  apply shortest_interval_contained lr order (add.trans sum.symm)
  unfold distance
  unfold distance at lower
  omega

private theorem mem_tag_step {t : Nat → Nat → Nat} {a h : Nat} {ks : List Nat}
    (ha : a ∈ tags t h ks) : ∃ x y, (x,y) ∈ steps h ks ∧ t x y=a := by
  induction ks generalizing h with
  | nil => simp [tags] at ha
  | cons k ks ih =>
    rcases List.mem_cons.mp ha with eq | tail
    · exact ⟨h,k,List.mem_cons_self,eq.symm⟩
    · obtain ⟨x,y,mem,eq⟩ := ih tail
      exact ⟨x,y,List.mem_cons_of_mem _ mem,eq⟩

/-- The walk must traverse this cut on a transition that actually emits a. -/
theorem forced_crossing_step {A ks : List Nat} (real : OddWalkRealizable A)
    (support : ∀ n, n ∈ emissions 0 0 ks ↔ n ∈ A) {a j : Nat} (ha : a∈A)
    (left : witnessLeft A a ≤ j) (right : j < witnessRight A a) :
    ∃ x y, (x,y)∈steps 0 ks ∧ x+y=a ∧ ((x≤j ∧ j<y) ∨ (y≤j ∧ j<x)) := by
  have zero := ((root_component_criterion A).mp real).1
  have reach := walk_vertices_reachable ks (show Reaches A 0 0 from .refl zero) (fun n => (support n).mp)
  obtain ⟨_,_,_,_,cost⟩ := shortest_witness_endpoints real ha
  have tagged := tags_of_emission (tag := Nat.add) 0 ks ((support a).mpr ha) (by
    intro x hx eq
    have z := witnessCost_double (reach _ hx)
    rw [eq] at z
    omega) (fun _ _ _ _ e => e)
  obtain ⟨x,y,mem,sum⟩ := mem_tag_step tagged
  change x+y=a at sum
  obtain ⟨hx,hy,_⟩ := step_data 0 ks mem
  refine ⟨x,y,mem,sum,?_⟩
  rcases le_total x y with ord | ord
  · have := smallest_witness_interval real ha (reach _ hx) (reach _ hy) ord sum
    omega
  · have := smallest_witness_interval real ha (reach _ hy) (reach _ hx) ord (by omega)
    omega

end HiddenDegree.Walk
