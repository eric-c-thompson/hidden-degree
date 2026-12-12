import HiddenDegree.ForcedCuts

namespace HiddenDegree.Walk

theorem endpoints_at_maximum {A : List Nat} {r : Nat} (real : OddWalkRealizable A)
    (top : 2*r∈A) (cap : ∀ a∈A,a≤2*r) :
    Reaches A 0 0 ∧ Reaches A 0 r ∧ ∀ x, Reaches A 0 x → x≤r := by
  obtain ⟨hz,represent⟩ := (root_component_criterion A).mp real
  have height (x) (h : Reaches A 0 x) : x≤r := by have := cap _ h.formal; omega
  obtain ⟨x,y,hx,hy,eq⟩ := represent _ top
  have := height x hx
  have := height y hy
  exact ⟨.refl hz,(show x=r by omega) ▸ hx,height⟩

private def exampleLabels : List Nat := [0,2,5,6,10]

theorem example_component (v : Nat) : Reaches [0,2,5,6,10] 0 v ↔ v=0 ∨ v=1 ∨ v=5 := by
  have root : Reaches exampleLabels 0 0 := .refl (by decide)
  have five : Reaches exampleLabels 0 5 := .step root (by decide) (by decide) (by decide)
  have one : Reaches exampleLabels 0 1 := .step five (by decide) (by decide) (by decide)
  constructor
  · intro h
    have upper := reachable_in_closed (a := exampleLabels) (c := [0,1,5]) (by decide) (by simp) h
    simpa using upper
  · rintro (rfl | rfl | rfl) <;> assumption

theorem example_inaccessible : 3∈formalVertices [0,2,5,6,10] ∧ ¬Reaches [0,2,5,6,10] 0 3 := by
  rw [example_component]
  decide

theorem example_six_representation (x y : Nat) : Reaches [0,2,5,6,10] 0 x ∧
    Reaches [0,2,5,6,10] 0 y ∧ x+y=6 ↔ (x=1 ∧ y=5) ∨ (x=5 ∧ y=1) := by
  rw [example_component,example_component]
  omega

theorem example_realizable : OddWalkRealizable [0,2,5,6,10] := by
  apply (root_component_criterion _).mpr
  refine ⟨by decide,?_⟩
  intro n hn
  simp at hn
  simp_rw [example_component]
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,0,by decide,by decide,rfl⟩
  · exact ⟨1,1,by decide,by decide,rfl⟩
  · exact ⟨0,5,by decide,by decide,rfl⟩
  · exact ⟨1,5,by decide,by decide,rfl⟩
  · exact ⟨5,5,by decide,by decide,rfl⟩

end HiddenDegree.Walk
