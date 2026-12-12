import HiddenDegree.RoutingUpper

namespace HiddenDegree.WalkToGraphTrace
open Walk MidpointGraphs Routing

/-- Delete only repeated consecutive heights when interpreting a valid list
as a walk in the simple graph. This preserves both cost and every emitted label. -/
theorem convert {A : List Nat} (x : vertices A) (xs : List Nat) (valid : Valid A x.val xs) :
    ∃ y : vertices A, ∃ p : (reachableGraph A).Walk x y,
      y.val=endpoint x.val xs ∧ Walk.length x.val (tailHeights p)=Walk.length x.val xs ∧
      ∀ a, a∈emissions 0 x.val (tailHeights p) ↔ a∈emissions 0 x.val xs := by
  induction xs generalizing x with
  | nil => exact ⟨x,.nil,rfl,rfl,fun _ => Iff.rfl⟩
  | cons b xs ih =>
    have rest : Valid A b xs := fun n hn => valid _ (by simp [emissions,hn])
    by_cases same : b=x.val
    · subst b
      obtain ⟨y,p,last,price,full⟩ := ih x rest
      refine ⟨y,p,last,price.trans (omit_stationary_length ..).symm,?_⟩
      intro a
      exact (full a).trans (omit_stationary_emissions ..).symm
    · have fb : 2*b∈A := rest _ (by simpa using vertex_emission 0 b xs)
      have sum : x.val+b∈A := valid _ (by simp [emissions])
      have reached : Reaches A 0 b := .step (mem_vertices.mp x.property) fb (Ne.symm same) sum
      let z : vertices A := ⟨b,mem_vertices.mpr reached⟩
      obtain ⟨y,p,last,price,full⟩ := ih z rest
      have edge : (reachableGraph A).Adj x z := ⟨fun h => same (congrArg Subtype.val h.symm),sum⟩
      refine ⟨y,.cons edge p,last,?_,?_⟩
      · change distance x.val b + Walk.length z.val (tailHeights p) =
          distance x.val b + Walk.length z.val xs
        rw [price]
      · intro a
        change a∈emissions 0 x.val (z.val::tailHeights p) ↔ a∈emissions 0 x.val (z.val::xs)
        simp only [emissions,List.mem_cons,full]

end HiddenDegree.WalkToGraphTrace
