import HiddenDegree.FiniteWitnessTravel
import HiddenDegree.FiniteWitnessTrees

namespace HiddenDegree.ExtremalWitnesses.Travel
open Walk

def steps (h : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | k::ks => (min h k,max h k)::steps k ks

private def isBridge (c : Cut) (e : Nat × Nat) (ε : Nat) (v counts : List Nat) :=
  v.all fun x => v.all fun y => decide (ε+x+y∈counts → delta c x y≠0 → (min x y,max x y)=e)

private theorem occurs {c : Cut} {e : Nat × Nat} {ε : Nat} {v counts : List Nat}
    (cert : isBridge c e ε v counts=true) (h : Nat) (ks : List Nat)
    (vs : ∀ x∈h::ks,x∈v) (ok : ∀ a∈emissions ε h ks,a∈counts)
    (moved : 0<crossings c h ks) : e∈steps h ks := by
  induction ks generalizing h with
  | nil => simp [crossings] at moved
  | cons k ks ih =>
    by_cases stayed : delta c h k=0
    · have tail : 0<crossings c k ks := by simpa [crossings,stayed] using moved
      exact List.mem_cons_of_mem _ (ih k (fun x hx => vs _ (List.mem_cons_of_mem _ hx))
        (fun a ha => ok a (by simp [emissions,ha])) tail)
    · have table := List.all_eq_true.mp (List.all_eq_true.mp cert h (vs _ (by simp))) k (vs _ (by simp))
      have eq := of_decide_eq_true table (ok _ (by simp [emissions])) stayed
      simp [steps,eq]

private def requirements (pairs : List (Cut × (Nat × Nat))) (ε h t : Nat) (v counts : List Nat) :=
  pairs.all fun (c,e) => isBridge c e ε v counts && decide (0<delta c h c.witness+delta c c.witness t)

private theorem traversed {pairs : List (Cut × (Nat × Nat))} {ε h t : Nat} {v counts : List Nat}
    (cert : requirements pairs ε h t v counts=true) (ks : List Nat) (dest : endpoint h ks=t)
    (vs : ∀ x∈h::ks,x∈v) (ok : ∀ a∈emissions ε h ks,a∈counts)
    (witness : ∀ p∈pairs,p.1.witness∈h::ks) :
    ∀ p∈pairs,p.2∈steps h ks := by
  intro ⟨c,e⟩ mem
  have ⟨bridge,positive⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert (c,e) mem)
  have cost := via c h ks c.witness (witness (c,e) mem)
  rw [dest] at cost
  exact occurs bridge h ks vs ok (lt_of_lt_of_le (of_decide_eq_true positive) cost)

theorem even_traverses (ks : List Nat) (dest : endpoint 7 ks=1)
    (vertices : ∀ x∈7::ks,x∈evenVertices) (legal : ∀ z∈emissions 0 7 ks,z∈evenCounts)
    (two : 2∈ks) (nine : 9∈ks) : ∀ e∈evenEdges,e∈steps 7 ks := by
  let pairs := evenCuts.zip evenEdges
  have cert : requirements pairs 0 7 1 evenVertices evenCounts=true := by decide
  have allowed : pairs.all (fun p => decide (p.1.witness∈[7,2,9]))=true := by decide
  have all := traversed cert ks dest vertices legal (fun p mem => by
    have x := of_decide_eq_true (List.all_eq_true.mp allowed p mem)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at x
    rcases x with eq|eq|eq <;> simp [eq,two,nine])
  have equals : pairs.map Prod.snd=evenEdges := by decide
  intro e he
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp (equals ▸ he : e∈pairs.map Prod.snd)
  exact all p mem

theorem odd_traverses (ks : List Nat) (dest : endpoint 0 ks=0)
    (vertices : ∀ x∈0::ks,x∈oddVertices) (legal : ∀ z∈emissions 1 0 ks,z∈oddCounts)
    (three : 3∈ks) (nine : 9∈ks) (eleven : 11∈ks) (twelve : 12∈ks) : ∀ e∈oddEdges,e∈steps 0 ks := by
  let pairs := oddCuts.zip oddEdges
  have cert : requirements pairs 1 0 0 oddVertices oddCounts=true := by decide
  have allowed : pairs.all (fun p => decide (p.1.witness∈[3,9,11,12]))=true := by decide
  have all := traversed cert ks dest vertices legal (fun p mem => by
    have x := of_decide_eq_true (List.all_eq_true.mp allowed p mem)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at x
    rcases x with eq|eq|eq|eq <;> simp [eq,three,nine,eleven,twelve])
  have equals : pairs.map Prod.snd=oddEdges := by decide
  intro e he
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp (equals ▸ he : e∈pairs.map Prod.snd)
  exact all p mem

end HiddenDegree.ExtremalWitnesses.Travel
