import HiddenDegree.ArcCover

namespace HiddenDegree.ArcCover
open Walk MidpointGraphs PolynomialFibers WalkRealization PolynomialSweep
noncomputable section

/-- An even route pays for its first step separately and ends at height one.
The entry emits zero and k. All remaining classes must be covered by arcs,
including zero-cost loops for regular labels. -/
def evenPostmanCosts (S : Finset Nat) : Set Nat :=
  {d | ∃ k,0<k ∧ k∈S ∧ 2*k∈S ∧ ∃ es,
    route S.toList k es 1 ∧ (∀ e∈es,0<e.2) ∧
    (∀ n∈S,n=0 ∨ n=k ∨ n∈es.map label) ∧ d=1+k+(es.map price).sum}

private theorem positive_arcs {a : Nat} {xs : List Nat} (start : 0<a) (pos : ∀ x∈xs,0<x) :
    ∀ e∈encode a xs,0<e.2 := by
  induction xs generalizing a with
  | nil => simpa [encode] using start
  | cons b xs ih =>
    have hb := pos b List.mem_cons_self
    intro e he
    simp only [encode,List.mem_cons] at he
    rcases he with rfl|rfl|rest
    · exact start
    · exact hb
    · exact ih hb (fun x hx => pos x (List.mem_cons_of_mem _ hx)) e rest

theorem even_cost_sets_equal {S : Finset Nat} (zero : 0∈S) :
    evenPostmanCosts S={d | ∃ xs,Represents S xs ∧ d=1+length 0 xs} := by
  have root : Reaches S.toList 0 0 := .refl (by simpa using zero)
  have entry {k : Nat} (pos : 0<k) (label : k∈S) (height : 2*k∈S) :
      Reaches S.toList 0 k := .step root (Finset.mem_toList.mpr height) (by omega) (by simpa using label)
  ext d
  constructor
  · rintro ⟨k,pos,step,doubled,es,valid,positive,hits,rfl⟩
    obtain ⟨ep,cost,labels,support⟩ := decode_route valid (mem_vertices.mpr (entry pos step doubled))
    have adm : EvenAdmissible (k::es.map Prod.snd) := by
      refine ⟨ep,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact pos
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
        exact positive e he
    have supp : (emissions 0 0 (k::es.map Prod.snd)).toFinset=S := by
      ext n
      simp only [List.mem_toFinset,emissions,Nat.zero_add,Nat.mul_zero,List.mem_cons]
      constructor
      · rintro (rfl|rfl|h)
        · exact zero
        · exact step
        · exact Finset.mem_toList.mp (labels n h)
      · intro hn
        rcases hits n hn with a|b|hit
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (support n hit))
    refine ⟨_,by simpa only [Represents,if_pos zero] using And.intro adm supp,?_⟩
    simp [length,distance,cost,Nat.add_assoc]
  · rintro ⟨xs,rep,rfl⟩
    obtain ⟨adm,supp⟩ : EvenAdmissible xs ∧ (emissions 0 0 xs).toFinset=S := by
      simpa only [Represents,if_pos zero] using rep
    cases xs with
    | nil => simp [EvenAdmissible,endpoint] at adm
    | cons k xs =>
      have pos := adm.2 k List.mem_cons_self
      have nextPos (x) (hx : x∈xs) := adm.2 x (List.mem_cons_of_mem _ hx)
      have occurs (n) : n∈S ↔ n=0 ∨ n=k ∨ n∈emissions 0 k xs := by
        rw [←supp]
        simp [emissions]
      have step := (occurs k).mpr (Or.inr (Or.inl rfl))
      have valid : Valid S.toList k xs := fun n hn =>
        Finset.mem_toList.mpr ((occurs n).mpr (Or.inr (Or.inr hn)))
      have doubled : 2*k∈S := Finset.mem_toList.mp (valid _ (by simpa using vertex_emission 0 k xs))
      have R := encode_route xs (entry pos step doubled) valid
      have endAt : endpoint k xs=1 := adm.1
      rw [endAt] at R
      refine ⟨k,pos,step,doubled,encode k xs,R,positive_arcs pos nextPos,?_,?_⟩
      · intro n hn
        rw [encode_labels]
        exact (occurs n).mp hn
      · simp [encode_cost,length,distance,Nat.add_assoc]

theorem even_postman_minimum {S : Finset Nat} (zero : 0∈S) (real : Realizable S) :
    IsLeast (evenPostmanCosts S) (minimumDegree S real) := by
  rw [even_cost_sets_equal zero]
  obtain ⟨xs,adm,labels,upper⟩ := minimumDegree_walk real
  have rep : Represents S xs := ⟨adm,Finset.ext (fun n => List.mem_toFinset.trans (labels n))⟩
  obtain ⟨p,hp,sp⟩ := representing_polynomial rep
  have low := (minimumDegree_le real p sp).trans_eq hp
  refine ⟨⟨xs,rep,le_antisymm low upper⟩,?_⟩
  rintro d ⟨ys,hr,rfl⟩
  obtain ⟨q,c,e⟩ := representing_polynomial hr
  exact (minimumDegree_le real q e).trans_eq c

end
end HiddenDegree.ArcCover
