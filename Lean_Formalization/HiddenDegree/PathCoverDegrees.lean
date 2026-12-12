import HiddenDegree.PathCoverTravel

namespace HiddenDegree.PathCoverTravel
open Walk EvenShadow PolynomialFibers PolynomialBounds PolynomialConsequences CompulsoryEntryTravel
open private length_append from HiddenDegree.EvenShadow
noncomputable section

/-- The reachable vertices, their order, and the pairs capable of producing
the terminal doubled label. These conditions refer to the supplied path. -/
structure OrderedPath (v : Nat → Nat) (m : Nat) : Prop where
  origin : v 0=0
  inject : ∀ i≤m,∀ j≤m,v i=v j → i=j
  vertices : ∀ x,Reaches (labels v m) 0 x ↔ ∃ i≤m,x=v i
  adjacent : ∀ i≤m,∀ j≤m,v i+v j∈labels v m → i=j ∨ i+1=j ∨ j+1=i
  terminal : ∀ i≤m,∀ j≤m,v i+v j=2*v m → i=m

private def potential (v : Nat → Nat) (m x : Nat) : Nat := by
  classical
  exact if h : ∃ i≤m,x=v i then GridBands.length v (Nat.find h) else 0

private theorem potential_at {v m} (P : OrderedPath v m) {i} (h : i≤m) :
    potential v m (v i)=GridBands.length v i := by
  have ex : ∃ j≤m,v i=v j := ⟨i,h,rfl⟩
  have spec := Nat.find_spec ex
  have eq := P.inject i h _ spec.1 spec.2
  simp [potential,dif_pos ex,← eq]

private theorem step {v m} (P : OrderedPath v m) (x y)
    (hx : Reaches (labels v m) 0 x) (hy : Reaches (labels v m) 0 y)
    (lab : x+y∈labels v m) :
    potential v m x ≤ potential v m y+distance x y ∧
    potential v m y ≤ potential v m x+distance x y := by
  obtain ⟨i,hi,rfl⟩ := (P.vertices _).mp hx
  obtain ⟨j,hj,rfl⟩ := (P.vertices _).mp hy
  rw [potential_at P hi,potential_at P hj]
  rcases P.adjacent i hi j hj lab with rfl|rfl|he
  · simp [distance]
  · simp [GridBands.length,Finset.sum_range_succ] <;> omega
  · subst i
    have symm : distance (v (j+1)) (v j)=distance (v j) (v (j+1)) := Nat.add_comm ..
    simp [GridBands.length,Finset.sum_range_succ,symm] <;> omega

private theorem visit {v m} (P : OrderedPath v m) {xs}
    (support : ∀ a,a∈emissions 0 0 xs ↔ a∈labels v m) : v m∈0::xs := by
  have root := (P.vertices 0).mpr ⟨0,Nat.zero_le _,P.origin.symm⟩
  have occurs := (support _).mpr ((mem_labels ..).mpr (Or.inl ⟨m,le_rfl,rfl⟩))
  obtain ⟨x,hx,y,hy,sum⟩ := emission_representation 0 xs occurs
  have reach := walk_vertices_reachable xs root (fun a ha => (support a).mp ha)
  obtain ⟨i,hi,rfl⟩ := (P.vertices _).mp (reach x hx)
  obtain ⟨j,hj,rfl⟩ := (P.vertices _).mp (reach y hy)
  simpa only [P.terminal i hi j hj sum] using hx

theorem odd_exact {v m} (P : OrderedPath v m) :
    minimumDegree _ (odd_spectrum_realizable (real (m := m) P.origin))=1+2*GridBands.length v m := by
  let h := real (m := m) P.origin
  rw [odd_minimum_degree h]
  have root := (P.vertices 0).mpr ⟨0,Nat.zero_le _,P.origin.symm⟩
  have atZero : potential v m 0=0 := by
    simpa only [P.origin,GridBands.length,Finset.range_zero,Finset.sum_empty] using potential_at P (Nat.zero_le m)
  obtain ⟨xs,ends,cost,full⟩ := CollapseComparison.minimum_attained h
  have var := (variation _ (step P) root (fun a ha => (full a).mp ha)).2.2 _ (visit P full)
  change endpoint 0 xs=0 at ends
  rw [ends,atZero,potential_at P le_rfl] at var
  let ys := out v m++back v m
  have fin : endpoint (v 0) ys=v 0 := by dsimp [ys]; rw [endpoint_append,last_out,last_back]
  have cover (a) : a∈emissions 0 (v 0) ys ↔ a∈labels v m := by
    dsimp [ys]; rw [mem_emissions_append,last_out,back_emits]; exact ⟨fun h => h.elim id id,Or.inr⟩
  have costY : Walk.length (v 0) ys=2*GridBands.length v m := by
    dsimp [ys]; rw [length_append,last_out,(travel v m).1,(travel v m).2]; omega
  have up : CollapseComparison.minimum (labels v m) h≤1+2*GridBands.length v m :=
    Nat.sInf_le (s := CollapseComparison.walkCosts _) ⟨ys,by simpa only [P.origin] using fin,
      by simpa only [P.origin] using congrArg (1+·) costY,by simpa only [P.origin] using cover⟩
  omega

theorem open_exact {v m} (P : OrderedPath v m) :
    sInf (openCosts (labels v m) (v m))=GridBands.length v m := by
  have p0 : potential v m 0=0 := by
    simpa only [P.origin,GridBands.length,Finset.range_zero,Finset.sum_empty] using potential_at P (Nat.zero_le m)
  have reach := (P.vertices _).mpr ⟨m,le_rfl,rfl⟩
  have attainable : GridBands.length v m∈openCosts (labels v m) (v m) :=
    ⟨back v m,(last_back v m).trans P.origin,back_emits v m,(travel v m).2⟩
  apply Nat.le_antisymm (Nat.sInf_le attainable)
  obtain ⟨xs,ends,full,cost⟩ := Nat.sInf_mem (s := openCosts (labels v m) (v m)) ⟨_,attainable⟩
  have b := (variation _ (step P) reach (fun a ha => (full a).mp ha)).1
  rwa [potential_at P le_rfl,ends,p0,Nat.zero_add,cost] at b

end
end HiddenDegree.PathCoverTravel
