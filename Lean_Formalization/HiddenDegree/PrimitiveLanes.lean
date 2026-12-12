import HiddenDegree.PrimitiveTreeCheck

/-! Edges in the residue-class paths of the count-five construction. -/
namespace HiddenDegree.PrimitiveCertificateTree

private theorem chain_snoc (xs : List Nat) (x y z : Nat) :
    (x,y) ∈ chain (xs++[z]) ↔ (x,y) ∈ chain xs ∨
      (xs.getLast? = some x ∧ y=z) := by
  induction xs with
  | nil => simp [chain]
  | cons a xs ih =>
    cases xs with
    | nil => simp [chain,eq_comm]
    | cons b bs =>
      simp only [List.cons_append,chain,List.mem_cons,List.getLast?_cons_cons] at *
      rw [ih,or_assoc]

private def arcs (rooted : Bool) (xs : List Nat) : List (Nat × Nat) :=
  match xs with
  | [] => []
  | a::_ => (if rooted then [(0,a)] else []) ++ chain xs

private theorem arcs_snoc (rooted : Bool) (xs : List Nat) (x y z : Nat) :
    (x,y) ∈ arcs rooted (xs++[z]) ↔ (x,y) ∈ arcs rooted xs ∨
      ((xs.getLast? = some x ∨ (xs.getLast? = none ∧ rooted=true ∧ x=0)) ∧ y=z) := by
  cases xs with
  | nil => cases rooted <;> simp [arcs,chain]
  | cons a xs =>
    have e := chain_snoc (a::xs) x y z
    simp only [List.cons_append] at e
    simp only [List.cons_append,arcs,List.mem_append,e,List.getLast?_eq_none_iff]
    simp [or_assoc]

private def points (n s t : Nat) : List Nat :=
  ((List.range n).filter (fun j => j%4=s)).map (t*·)

private theorem points_next (n s t : Nat) :
    points (n+1) s t = if n%4=s then points n s t ++ [t*n] else points n s t := by
  by_cases h : n%4=s <;> simp [points,List.range_succ,h]

private theorem points_last {n s : Nat} (t : Nat) (hit : n%4=s) :
    (points n s t).getLast? = if n<4 then none else some (t*(n-4)) := by
  by_cases small : n<4
  · rw [if_pos small,List.getLast?_eq_none_iff]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    simp only [points,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq] at hx
    obtain ⟨j,lt,r,_⟩ := hx
    omega
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
    have h₀ : k%4=s := by omega
    have h₁ : (k+1)%4≠s := by omega
    have h₂ : (k+2)%4≠s := by omega
    have h₃ : (k+3)%4≠s := by omega
    rw [points_next,if_neg h₃,points_next,if_neg h₂,points_next,if_neg h₁,
        points_next,if_pos h₀,List.getLast?_concat,if_neg small]
    simp

theorem lane_iff (n s t : Nat) (rooted : Bool) (x y : Nat) :
    (x,y) ∈ lane n s t rooted ↔ ∃ j<n, j%4=s ∧ (rooted=true ∨ 4≤j) ∧
      x=t*(j-4) ∧ y=t*j := by
  change (x,y) ∈ arcs rooted (points n s t) ↔ _
  induction n with
  | zero => simp [points,arcs]
  | succ n ih =>
    have split (P : Nat → Prop) : (∃ j<n+1, P j) ↔ (∃ j<n, P j) ∨ P n := by
      constructor
      · rintro ⟨j,lt,h⟩
        rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|lt'
        · exact Or.inr h
        · exact Or.inl ⟨_,lt',h⟩
      · rintro (⟨j,lt,h⟩|h)
        · exact ⟨_,by omega,h⟩
        · exact ⟨n,by omega,h⟩
    rw [split,points_next]
    by_cases h : n%4=s
    · rw [if_pos h,arcs_snoc,ih,points_last t h]
      by_cases sm : n<4
      · have d : n-4=0 := by omega
        simp [h,sm,d,show ¬4≤n by omega,and_assoc]
      · simp [h,sm,show 4≤n by omega,eq_comm]
    · rw [if_neg h,ih]
      simp only [h,false_and,or_false]

theorem old_lanes (q x y : Nat) :
    ((x,y)∈lane (2*q) 1 8 true ∨ (x,y)∈lane (2*q) 3 8 true) ↔
      y%16=8 ∧ y<16*q ∧ x=y-32 := by
  rw [lane_iff,lane_iff]
  constructor
  · rintro (⟨j,h,r,_,e,f⟩|⟨j,h,r,_,e,f⟩) <;> omega
  · intro h
    by_cases a : y/8%4=1
    · exact Or.inl ⟨y/8,by omega,a,Or.inl rfl,by omega,by omega⟩
    · exact Or.inr ⟨y/8,by omega,by omega,Or.inl rfl,by omega,by omega⟩

theorem new_lanes (q x y : Nat) :
    ((x,y)∈lane (2*(2*q)) 1 4 false ∨ (x,y)∈lane (2*(2*q)) 3 4 false) ↔
      y%8=4 ∧ 16≤y ∧ y<16*q ∧ x=y-16 := by
  rw [lane_iff,lane_iff]
  simp only [Bool.false_eq_true,false_or]
  constructor
  · rintro (⟨j,h,r,b,e,f⟩|⟨j,h,r,b,e,f⟩) <;> omega
  · intro h
    by_cases a : y/4%4=1
    · exact Or.inl ⟨y/4,by omega,a,by omega,by omega,by omega⟩
    · exact Or.inr ⟨y/4,by omega,by omega,by omega,by omega,by omega⟩

end HiddenDegree.PrimitiveCertificateTree
