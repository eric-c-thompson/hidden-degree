import HiddenDegree.EvenLeafDegree

namespace HiddenDegree.LeafColumns
open Walk
noncomputable section

theorem even_sizes_iff (k : Nat) :
    ((column 1 k).length%2=0 ∧ (column 3 k).length%2=0) ↔ k%4=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<4
    · interval_cases k <;> decide
    obtain ⟨n,rfl⟩ : ∃ n,k=n+4 := ⟨k-4,by omega⟩
    have prev := ih n (by omega)
    rcases four_columns n with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b] <;> simp only [List.length_cons] <;> omega

theorem vertex_E (k x : Nat) :
    2*x∈E k ↔ x=0 ∨ x=1 ∨ (x%2=0 ∧ x≤2*k) := by
  rw [E_test]; omega

theorem center_leaf {k j : Nat} (pos : 0<j) (le : j≤k) :
    1+2*j∈E k ∧ 2*(2*j)∈E k ∧ 2*j-1∈leaves k := by
  rw [E_test,vertex_E,leaf_iff]; omega

theorem clique_E {k i j : Nat} (pi : 0 < i) (pj : 0 < j) (bi : i ≤ k) (bj : j ≤ k) :
    2*i+2*j∈E k ↔ i%2=j%2 := by
  rw [E_test]; omega

theorem entry_E {k : Nat} (xs : List Nat) (supp : (emissions 0 0 xs).toFinset=E k)
    (adm : EvenAdmissible xs) : ∃ j ys, xs=2*j::ys ∧ 1≤j ∧ j≤k ∧ (j=1 ∨ j%2=0) := by
  cases xs with
  | nil => have := adm.1; simp [endpoint] at this
  | cons a xs =>
    have p := adm.2 a (by simp)
    have e : a∈E k := by rw [←supp]; simp [emissions]
    have v : 2*a∈E k := by
      rw [←supp,List.mem_toFinset,emissions]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa using vertex_emission 0 a xs))
    rw [E_test] at e
    rw [vertex_E] at v
    exact ⟨a/2,xs,by rw [show 2*(a/2)=a by omega],by omega,by omega,by omega⟩

private theorem odd_transition {n : Nat} (odd : n%2=1) (a : Nat) (xs : List Nat)
    (hit : n∈emissions 0 a xs) :
    ∃ x y,(x,y)∈Walk.steps a xs ∧ x+y=n ∧
      2*x∈emissions 0 a xs ∧ 2*y∈emissions 0 a xs := by
  induction xs generalizing a with
  | nil => simp [emissions] at hit; omega
  | cons b xs ih =>
    simp only [emissions,List.mem_cons,Nat.zero_add] at hit
    rcases hit with eq|eq|h
    · omega
    · have vb : 2*b∈emissions 0 b xs := by simpa using vertex_emission 0 b xs
      exact ⟨a,b,List.mem_cons_self,eq.symm,by simp [emissions],by simp [emissions,vb]⟩
    · obtain ⟨x,y,step,sum,vx,vy⟩ := ih b h
      exact ⟨x,y,List.mem_cons_of_mem _ step,sum,by simp [emissions,vx],by simp [emissions,vy]⟩

theorem mandatory_spoke {k j : Nat} (pos : 0<j) (le : j≤k) (xs : List Nat)
    (supp : (emissions 0 0 xs).toFinset=E k) :
    (1,2*j)∈Walk.steps 0 xs ∨ (2*j,1)∈Walk.steps 0 xs := by
  have mem (n) : n∈emissions 0 0 xs ↔ n∈E k := by rw [←supp,List.mem_toFinset]
  obtain ⟨x,y,step,sum,hx,hy⟩ := odd_transition (n := 1+2*j) (by omega) 0 xs
    ((mem _).mpr (center_leaf pos le).1)
  have a := (vertex_E ..).mp ((mem _).mp hx)
  have b := (vertex_E ..).mp ((mem _).mp hy)
  rcases (by omega : (x=1 ∧ y=2*j) ∨ (x=2*j ∧ y=1)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl step
  · exact Or.inr step

end
end HiddenDegree.LeafColumns
