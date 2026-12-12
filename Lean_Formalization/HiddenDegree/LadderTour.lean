import HiddenDegree.LadderEdges
import HiddenDegree.PolynomialConsequences

namespace HiddenDegree.LadderTour
open Walk LadderHeights PolynomialFibers PolynomialBounds PolynomialConsequences

/-- The outward path alternates sides. At every positive group it makes
one trip to the opposite outer vertex and back. -/
def side (v : Nat → Nat) (i : Nat) := if i%2=0 then v i+4 else v i-4
def opposite (v : Nat → Nat) (i : Nat) := if i%2=0 then v i-4 else v i+4

def outward (v : Nat → Nat) : Nat → List Nat
  | 0 => [4]
  | i+1 => outward v i ++ [side v (i+1), opposite v (i+1), side v (i+1)]

def back (v : Nat → Nat) : Nat → List Nat
  | 0 => [0]
  | i+1 => side v i :: back v i

private theorem length_join (h : Nat) (l k : List Nat) :
    Walk.length h (l++k)=Walk.length h l+Walk.length (endpoint h l) k := by
  induction l generalizing h with
  | nil => simp [Walk.length,endpoint]
  | cons x xs ih => simp [Walk.length,endpoint,ih,Nat.add_assoc]

private theorem crossing {n H} (C : Centers n H) {i} (hi : i < n) :
    side C.v i+side C.v (i+1)=C.v i+C.v (i+1) := by
  have p : 64 ≤ C.v (i+1) := positive_center C hi (Nat.succ_pos i)
  by_cases z : i=0
  · subst i; change 64 ≤ C.v 1 at p; simp [side,C.origin]; omega
  · have q := positive_center C (Nat.le_of_lt hi) (show 0 < i by omega)
    unfold side; split_ifs <;> omega

private theorem within {n H} (C : Centers n H) {i} (hi : i ≤ n) (pos : 0 < i) :
    side C.v i+opposite C.v i=2*C.v i ∧ distance (side C.v i) (opposite C.v i)=8 := by
  have := positive_center C hi pos
  unfold side opposite distance; split_ifs <;> omega

private theorem crossing_length {n H} (C : Centers n H) (i : Nat) :
    distance (side C.v i) (side C.v (i+1)) ≤ distance (C.v i) (C.v (i+1))+8 := by
  unfold side distance; split_ifs <;> omega

theorem last_out {n H} (C : Centers n H) (i : Nat) :
    endpoint 0 (outward C.v i)=side C.v i := by
  cases i with
  | zero => simp [outward,endpoint,side,C.origin]
  | succ i => simp [outward,endpoint_append,endpoint]

theorem last_back {n H} (C : Centers n H) (i : Nat) :
    endpoint (side C.v i) (back C.v i)=0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

private theorem label_succ {v : Nat → Nat} (i a : Nat) :
    a∈labels v (i+1) ↔ a∈labels v i ∨ a=v i+v (i+1) ∨ ∃ x∈group v (i+1), a=2*x := by
  simp only [mem_labels,mem_intended]
  constructor
  · rintro (four | ⟨x,⟨j,hj,hx⟩,eq⟩ | ⟨j,hj,eq⟩)
    · exact Or.inl (Or.inl four)
    · by_cases small : j ≤ i
      · exact Or.inl (Or.inr (Or.inl ⟨x,⟨j,small,hx⟩,eq⟩))
      · obtain rfl : j=i+1 := by omega
        exact Or.inr (Or.inr ⟨x,hx,eq.symm⟩)
    · by_cases small : j < i
      · exact Or.inl (Or.inr (Or.inr ⟨j,small,eq⟩))
      · obtain rfl : j=i := by omega
        exact Or.inr (Or.inl eq.symm)
  · rintro ((four | ⟨x,⟨j,hj,hx⟩,eq⟩ | ⟨j,hj,eq⟩) | eq | ⟨x,hx,eq⟩)
    · exact Or.inl four
    · exact Or.inr (Or.inl ⟨x,⟨j,by omega,hx⟩,eq⟩)
    · exact Or.inr (Or.inr ⟨j,by omega,eq⟩)
    · exact Or.inr (Or.inr ⟨i,by omega,eq.symm⟩)
    · exact Or.inr (Or.inl ⟨x,⟨i+1,by omega,hx⟩,eq.symm⟩)

private theorem side_group (v : Nat → Nat) (i : Nat) : side v i∈group v i := by
  rw [mem_group]; unfold side; split_ifs <;> omega

private theorem doubles (v : Nat → Nat) {i : Nat} (pos : 0 < i) (a : Nat) :
    (∃ x∈group v i,a=2*x) ↔ a=2*side v i ∨ a=2*opposite v i ∨ a=2*v i := by
  simp only [mem_group]; unfold side opposite; split_ifs <;> grind

theorem outward_cover {n H} (C : Centers n H) {i} (hi : i ≤ n) (a : Nat) :
    a∈emissions 0 0 (outward C.v i) ↔ a∈labels C.v i := by
  induction i with
  | zero =>
    simp [outward,emissions,mem_labels,mem_intended,group,C.origin]
    omega
  | succ i ih =>
    rw [outward,mem_emissions_append,ih (by omega),last_out,label_succ,doubles _ (Nat.succ_pos i)]
    have cross := crossing C hi
    have chord := (within C hi (Nat.succ_pos i)).1
    have old : 2*side C.v i∈labels C.v i := mem_labels.mpr (Or.inr (Or.inl
      ⟨_,mem_intended.mpr ⟨i,Nat.le_refl _,side_group ..⟩,rfl⟩))
    simp only [emissions,List.mem_cons,List.mem_singleton,Nat.zero_add]
    grind

theorem back_valid {n H} (C : Centers n H) {i} (hi : i ≤ n) :
    Valid (labels C.v i) (side C.v i) (back C.v i) := by
  intro a ha
  induction i with
  | zero =>
    simp [back,side,C.origin,emissions,mem_labels,mem_intended,group] at ha ⊢ <;> omega
  | succ i ih =>
    rw [label_succ]
    have cross := crossing C hi
    simp only [back,emissions,Nat.zero_add,List.mem_cons] at ha
    rcases ha with rfl | eq | old
    · exact Or.inr (Or.inr ⟨_,side_group ..,rfl⟩)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (ih (by omega) old)

theorem tour_length {n H} (C : Centers n H) {i} (hi : i ≤ n) :
    Walk.length 0 (outward C.v i)+Walk.length (side C.v i) (back C.v i) ≤
      2*GridBands.length C.v i+32*i+8 := by
  induction i with
  | zero => simp [outward,back,Walk.length,distance,side,C.origin,GridBands.length]
  | succ i ih =>
    have old := ih (by omega)
    have cross := crossing_length C i
    have chord := (within C hi (Nat.succ_pos i)).2
    have rev (a b : Nat) : distance a b=distance b a := Nat.add_comm ..
    simp only [outward,back,length_join,last_out,Walk.length,Nat.add_zero]
    unfold GridBands.length at *
    rw [Finset.sum_range_succ]
    rw [rev (opposite C.v (i+1)),rev (side C.v (i+1)) (side C.v i)]
    omega

theorem odd_upper {n H} (C : Centers n H) :
    minimumDegree (actualOddLabels (labels C.v n)) (odd_spectrum_realizable (realizable C)) ≤
      1+2*GridBands.length C.v n+32*n+8 := by
  let tour := outward C.v n ++ back C.v n
  have done : OddAdmissible tour := by simp [OddAdmissible,tour,endpoint_append,last_out,last_back]
  have cover (a) : a∈emissions 0 0 tour ↔ a∈labels C.v n := by
    rw [show tour=outward C.v n ++ back C.v n by rfl,mem_emissions_append,last_out,outward_cover C (Nat.le_refl n)]
    exact ⟨fun h => h.elim id (back_valid C (Nat.le_refl _) a),Or.inl⟩
  rw [odd_minimum_degree (realizable C)]
  have upper := Nat.sInf_le (s := CollapseComparison.walkCosts (labels C.v n)) ⟨tour,done,rfl,cover⟩
  have cost := tour_length C (Nat.le_refl n)
  change CollapseComparison.minimum _ _ ≤ _ 
  change sInf (CollapseComparison.walkCosts _) ≤ _
  change sInf (CollapseComparison.walkCosts (labels C.v n)) ≤ 1+Walk.length 0 tour at upper
  rw [show tour=outward C.v n ++ back C.v n by rfl,length_join,last_out] at upper
  omega

end HiddenDegree.LadderTour
