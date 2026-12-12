import HiddenDegree.LadderHeights

namespace HiddenDegree.LadderEdges
open Walk LadderHeights

theorem near_center {v i x} (hx : x∈group v i) : x≤v i+4 ∧ v i≤x+4 := by
  have := mem_group.mp hx
  omega

theorem group_unique {n H} (C : Centers n H) {i j x} (hi : i≤n) (hj : j≤n)
    (hx : x∈group C.v i) (hy : x∈group C.v j) : i=j := by
  have := near_center hx
  have := near_center hy
  have := C.multiple i
  have := C.multiple j
  exact C.injective i hi j hj (by omega)

theorem two_isolated {n H} (C : Centers n H) {x : Nat} (hf : 2*x∈labels C.v n) (ne : x≠2) :
    2+x∉labels C.v n := by
  intro allow
  have dl := divisible_label C allow
  rcases (formal C x).mp hf with p | e | ⟨i,_,eq⟩
  · have := divisible_vertex C p; omega
  · exact ne e
  · have := C.multiple i
    have := C.multiple (i+1)
    omega

/-- For distinct intended endpoints, cancellation of the offsets is
equivalent to the sum of the endpoints equalling the sum of their centers. -/
theorem edge_iff {n H} (C : Centers n H) {i j x y : Nat} (hi : i≤n) (hj : j≤n)
    (hx : x∈group C.v i) (hy : y∈group C.v j) (ne : x≠y) :
    x+y∈labels C.v n ↔
      (i=0 ∧ j=0 ∧ x+y=4) ∨
      (i=j ∧ 0<i ∧ x+y=2*C.v i) ∨
      ((i+1=j ∨ j+1=i) ∧ x+y=C.v i+C.v j) := by
  have nx := near_center hx
  have ny := near_center hy
  have mi := C.multiple i
  have mj := C.multiple j
  constructor
  · intro allow
    rcases mem_labels.mp allow with four | ⟨z,hz,eq⟩ | ⟨k,hk,eq⟩
    · have zi : C.v i=0 := by omega
      have zj : C.v j=0 := by omega
      exact Or.inl ⟨C.injective i hi 0 (Nat.zero_le _) (zi.trans C.origin.symm),
        C.injective j hj 0 (Nat.zero_le _) (zj.trans C.origin.symm),four⟩
    · obtain ⟨k,hk,inG⟩ := mem_intended.mp hz
      have nz := near_center inG
      have mk := C.multiple k
      obtain ⟨ik,jk⟩ := C.diagonal i hi j hj k hk (by omega)
      subst i
      subst j
      have gx := mem_group.mp hx
      have gy := mem_group.mp hy
      have gz := mem_group.mp inG
      by_cases root : k=0
      · subst k; rw [C.origin] at gx gy gz; omega
      · have pos := positive_center C hk (show 0<k by omega)
        exact Or.inr (Or.inl ⟨rfl,by omega,by omega⟩)
    · have := C.multiple k
      have := C.multiple (k+1)
      have base : C.v i+C.v j=C.v k+C.v (k+1) := by omega
      exact Or.inr (Or.inr ⟨C.consecutive i hi j hj k hk base,by omega⟩)
  · rintro (⟨_,_,e⟩ | ⟨_,_,e⟩ | ⟨adj,e⟩)
    · exact mem_labels.mpr (Or.inl e)
    · exact mem_labels.mpr (Or.inr (Or.inl ⟨_,mem_intended.mpr ⟨i,hi,mem_group.mpr (Or.inr (Or.inl rfl))⟩,e.symm⟩))
    · apply mem_labels.mpr
      apply Or.inr; apply Or.inr
      rcases adj with rfl | rfl
      · exact ⟨i,by omega,e.symm⟩
      · exact ⟨j,by omega,by omega⟩

theorem same_group {n H} (C : Centers n H) {i x y : Nat} (hi : i≤n)
    (hx : x∈group C.v i) (hy : y∈group C.v i) (order : x<y) :
    x+y∈labels C.v n ↔ (i=0 ∧ x=0 ∧ y=4) ∨ (0<i ∧ x=C.v i-4 ∧ y=C.v i+4) := by
  rw [edge_iff C hi hi hx hy order.ne]
  have gx := mem_group.mp hx
  have gy := mem_group.mp hy
  by_cases root : i=0
  · subst i; rw [C.origin] at *; omega
  · have := positive_center C hi (show 0<i by omega)
    omega

/-- A positive center has precisely the neighboring centers as neighbors
in the reachable graph. The attachment to the outer vertices is at zero. -/
theorem central_path {n H} (C : Centers n H) {i j y : Nat} (pos : 0<i) (hi : i≤n) (hj : j≤n)
    (hy : y∈group C.v j) :
    (C.v i≠y ∧ C.v i+y∈labels C.v n) ↔ (i+1=j ∨ j+1=i) ∧ y=C.v j := by
  have center : C.v i∈group C.v i := mem_group.mpr (Or.inr (Or.inl rfl))
  constructor
  · rintro ⟨ne,allow⟩
    have options := (edge_iff C hi hj center hy ne).mp allow
    omega
  · rintro ⟨adj,rfl⟩
    have ne : C.v i≠C.v j := fun eq => by have := C.injective i hi j hj eq; omega
    exact ⟨ne,(edge_iff C hi hj center hy ne).mpr (Or.inr (Or.inr ⟨adj,rfl⟩))⟩

/-- Emission of the doubled upper outer vertex forces an actual visit to it. -/
theorem outer_witness {n H} (C : Centers n H) {i x y : Nat} (hi : i≤n)
    (hx : x∈intended C.v n) (hy : y∈intended C.v n)
    (sum : x+y=2*(C.v i+4)) : x=C.v i+4 ∧ y=C.v i+4 := by
  obtain ⟨j,hj,gx⟩ := mem_intended.mp hx
  obtain ⟨k,hk,gy⟩ := mem_intended.mp hy
  have nx := near_center gx
  have ny := near_center gy
  have mi := C.multiple i
  have mj := C.multiple j
  have mk := C.multiple k
  obtain ⟨rfl,rfl⟩ := C.diagonal j hj k hk i hi (by omega)
  omega

end HiddenDegree.LadderEdges
