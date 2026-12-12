import HiddenDegree.LadderDistance

/-! The doubled odd tour in the supplementary certificates has exact length
2L+8. Moving to the chosen sides shortens each inter-group crossing by eight. -/
namespace HiddenDegree.LadderCertificateBounds
open Walk LadderTour LadderHeights LadderEntry LadderTravel LadderDistance EvenShadow PolynomialFibers
open PolynomialBounds PolynomialConsequences

theorem crossing {n H} (C : Centers n H) {i} (hi : i < n) :
    distance (side C.v i) (side C.v (i+1)) + 8 = distance (C.v i) (C.v (i+1)) := by
  have a := C.bands i (Nat.le_of_lt hi)
  have b := C.bands (i+1) hi
  have h := C.positive
  unfold side distance
  rcases a with a|a <;> rcases b with b|b <;> split_ifs <;> omega

private theorem join (x : Nat) (xs ys : List Nat) :
    Walk.length x (xs++ys)=Walk.length x xs+Walk.length (endpoint x xs) ys := by
  induction xs generalizing x with
  | nil => simp [Walk.length,endpoint]
  | cons y ys ih => simp [Walk.length,endpoint,ih,Nat.add_assoc]

theorem tour_exact {n H} (C : Centers n H) {i} (hi : i≤n) :
    Walk.length 0 (outward C.v i)+Walk.length (side C.v i) (back C.v i) =
      2*GridBands.length C.v i+8 := by
  induction i with
  | zero => simp [outward,back,Walk.length,distance,side,C.origin,GridBands.length]
  | succ i ih =>
    have old := ih (by omega)
    have cross := crossing C (i := i) (by omega)
    have p := positive_center C hi (Nat.succ_pos i)
    have chord : distance (side C.v (i+1)) (opposite C.v (i+1))=8 := by
      unfold side opposite distance
      split_ifs <;> omega
    have sym (a b : Nat) : distance a b=distance b a := Nat.add_comm .. 
    simp only [outward,back,join,last_out,Walk.length,Nat.add_zero]
    unfold GridBands.length at *
    rw [Finset.sum_range_succ, sym (opposite C.v (i+1)), sym (side C.v (i+1)) (side C.v i)]
    omega

theorem degree_upper {n H} (C : Centers n H) :
    minimumDegree (actualOddLabels (labels C.v n)) (odd_spectrum_realizable (realizable C)) ≤
      1+2*GridBands.length C.v n+8 := by
  let tour := outward C.v n ++ back C.v n
  have done : OddAdmissible tour := by simp [OddAdmissible,tour,endpoint_append,last_out,last_back]
  have cover (a) : a∈emissions 0 0 tour ↔ a∈labels C.v n := by
    rw [show tour=outward C.v n ++ back C.v n by rfl,mem_emissions_append,last_out,outward_cover C (Nat.le_refl n)]
    exact ⟨fun h => h.elim id (back_valid C (Nat.le_refl _) a),Or.inl⟩
  rw [odd_minimum_degree (realizable C)]
  have upper := Nat.sInf_le (s := CollapseComparison.walkCosts (labels C.v n)) ⟨tour,done,rfl,cover⟩
  change sInf (CollapseComparison.walkCosts _) ≤ _
  change sInf (CollapseComparison.walkCosts (labels C.v n)) ≤ 1+Walk.length 0 tour at upper
  rw [show tour=outward C.v n ++ back C.v n by rfl,join,last_out] at upper
  have eq := tour_exact C (Nat.le_refl n)
  omega

theorem defect_lower {n H} (C : Centers n H) (hn : 0<n) :
    (C.v n:ℤ)+(GridBands.length C.v n:ℤ)-16*(n:ℤ)-8 ≤
      PositiveDefect.defect (realizable C) (center_reached C (Nat.le_refl n)) := by
  have o := degree_upper C
  have e := even_lower C hn
  unfold PositiveDefect.defect
  dsimp only at e
  omega

theorem greatest {v : Nat → Nat} {n t : Nat} (ht : t≤n)
    (maximal : ∀ i≤n,v i≤v t) :
    IsGreatest (↑(augmentedSpectrum (labels v n) (v n)) : Set ℕ) (2*v t+10) := by
  have peak : v t+4∈intended v n :=
    mem_intended.mpr ⟨t,ht,mem_group.mpr (Or.inr (Or.inr rfl))⟩
  constructor
  · apply (mem_augmented _ _ _).mpr
    exact Or.inr (Or.inr ⟨2*(v t+4),mem_labels.mpr (Or.inr (Or.inl ⟨_,peak,rfl⟩)),by omega⟩)
  · intro a ha
    rcases (mem_augmented _ _ _).mp ha with rfl | rfl | ⟨s, hs, rfl⟩
    · omega
    · have := maximal n (le_refl _)
      omega
    · rcases mem_labels.mp hs with rfl | ⟨p,hp,rfl⟩ | ⟨i,hi,rfl⟩
      · omega
      · obtain ⟨j,hj,hp⟩ := mem_intended.mp hp
        have := maximal j hj
        rcases mem_group.mp hp with h | h | h <;> omega
      · have := maximal i (Nat.le_of_lt hi)
        have := maximal (i+1) hi
        omega

end HiddenDegree.LadderCertificateBounds
