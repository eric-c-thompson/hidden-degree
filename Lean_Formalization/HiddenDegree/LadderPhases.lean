import HiddenDegree.LadderDistance

namespace HiddenDegree.LadderPhases
open Walk LadderHeights LadderEdges LadderTour LadderTravel
noncomputable section

private theorem outer_residue {n H} (C : Centers n H) {i} (hi : i≤n) :
    (¬ 64 ∣ side C.v i) ∧ (0 < i → ¬ 64 ∣ opposite C.v i) := by
  have m := C.multiple i
  by_cases z : i=0
  · subst i; simp [side,C.origin]
  · have high := positive_center C hi (show 0 < i by omega)
    unfold side opposite; split_ifs <;> omega

/-- The published odd tour covers the support while omitting every positive center. -/
theorem odd_avoids {n H} (C : Centers n H) {j} (hj : j≤n) (jp : 0<j) :
    C.v j∉0::(outward C.v n ++ back C.v n) := by
  have nonzero := positive_center C hj jp
  have m := C.multiple j
  suffices h : ∀ i≤n, C.v j∉outward C.v i ∧ C.v j∉back C.v i by
    simp [List.mem_append,(h n le_rfl).1,(h n le_rfl).2]; omega
  intro i
  induction i with
  | zero => intro _; simp [outward,back]; omega
  | succ i ih =>
    intro bound
    obtain ⟨l,r⟩ := ih (by omega)
    have s := (outer_residue C bound).1
    have t := (outer_residue C bound).2 (Nat.succ_pos i)
    have w := (outer_residue C (show i≤n by omega)).1
    simp [outward,back,l,r]; omega

private theorem first_zero {h : Nat} (l : List Nat) (nonzero : h≠0) (e : endpoint h l=0) :
    ∃ a b, l=a++0::b ∧ 0∉a := by
  induction l generalizing h with
  | nil => exact False.elim (nonzero e)
  | cons k l ih =>
    by_cases z : k=0
    · subst k; exact ⟨[],l,rfl,by simp⟩
    · obtain ⟨a,b,eq,miss⟩ := ih z e
      exact ⟨k::a,b,by simp [eq],by simp [miss,Ne.symm z]⟩

private theorem before {n H} (C : Centers n H) {i} (hi : i≤n) (pos : 0 < i)
    (a : List Nat) (no : 0∉a)
    (vert : ∀ x∈a,x∈intended C.v n) (valid : Valid (labels C.v n) (C.v i) a) :
    ∀ x∈a, ∃ j≤n,x=C.v j := by
  induction a generalizing i with
  | nil => simp
  | cons k a ih =>
    obtain ⟨j,hj,gj⟩ := mem_intended.mp (vert k (by simp))
    have k0 : k≠0 := by intro eq; apply no; simp [eq]
    have eq : k=C.v j := by
      by_cases same : C.v i=k
      · have sameG := group_unique C hi hj (x := k) (by rw [← same]; exact mem_group.mpr (Or.inr (Or.inl rfl))) gj
        exact same.symm.trans (congrArg C.v sameG)
      · exact ((central_path C pos hi hj gj).mp ⟨same,valid _ (by simp [emissions])⟩).2
    have jp : 0 < j := by
      by_contra! z
      have h : j=0 := by omega
      exact k0 (by simpa [h,C.origin] using eq)
    have tail : Valid (labels C.v n) (C.v j) a := fun z hz => valid z (by simp [emissions,eq,hz])
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact ⟨j,hj,eq⟩
    · exact ih hj jp (fun h => no (List.mem_cons_of_mem _ h)) (fun z hz => vert z (List.mem_cons_of_mem _ hz)) tail x rest

theorem separate_phases {n H} (C : Centers n H) (hn : 0<n) (l : List Nat)
    (finish : endpoint (C.v n) l=0) (outer : C.v n+4∈C.v n::l)
    (verts : ∀ x∈C.v n::l,x∈intended C.v n) (valid : Valid (labels C.v n) (C.v n) l) :
    ∃ a b, l=a++0::b ∧ 0∉a ∧ (∀ x∈a,∃ j≤n,x=C.v j) ∧ C.v n+4∈b ∧
      GridBands.length C.v n≤Walk.length (C.v n) (a++[0]) ∧
      2*(GridBands.length C.v n:ℤ)-16*(n:ℤ)≤(Walk.length 0 b:ℤ) := by
  have positive := positive_center C (Nat.le_refl n) hn
  obtain ⟨a,b,rfl,no⟩ := first_zero l (by omega) finish
  let u := C.v n
  have ea : endpoint u (a++[0])=0 := by simp [endpoint_append,endpoint]
  have vA (x) (hx : x∈a) := verts x (by simp [hx])
  have both : Valid (labels C.v n) u ((a++[0])++b) := by
    simpa only [List.append_assoc,List.singleton_append] using valid
  have aValid : Valid (labels C.v n) u (a++[0]) := fun x hx =>
    both x ((mem_emissions_append 0 u x (a++[0]) b).mpr (Or.inl hx))
  have pure := before C (Nat.le_refl n) hn a no vA (fun x hx => aValid x ((mem_emissions_append 0 u x a [0]).mpr (Or.inl hx)))
  have outerB : u+4∈b := by
    simp only [List.mem_cons,List.mem_append] at outer
    rcases outer with h | h | h | h
    · omega
    · obtain ⟨j,_,eq⟩ := pure _ h
      have m := C.multiple n; have m' := C.multiple j; dsimp [u]; omega
    · omega
    · exact h
  have bValid : Valid (labels C.v n) 0 b := fun x hx =>
    both x ((mem_emissions_append 0 u x (a++[0]) b).mpr (Or.inr (by rwa [ea])))
  have v0 := verts 0 (by simp)
  have costA := cost_via C (a++[0]) u 0 (by simp)
    (fun x hx => verts x (by simpa [u,List.mem_append,or_assoc] using (show x∈C.v n::(a++[0]) ∨ x∈b from Or.inl hx))) aValid
  have costB := cost_via C b 0 (u+4) (List.mem_cons_of_mem _ outerB)
    (fun x hx => verts x (by simp only [List.mem_cons,List.mem_append] at hx ⊢; tauto)) bValid
  have ef : endpoint 0 b=0 := by simpa [endpoint_append,endpoint] using finish
  have zero : potential C 0=0 := by simpa [C.origin,GridBands.length] using center_potential C (Nat.zero_le n)
  have g : u+4∈group C.v n := mem_group.mpr (Or.inr (Or.inr rfl))
  have ex : ∃ j≤n,u+4∈group C.v j := ⟨n,le_rfl,g⟩
  have idx : level C (u+4)=n := by
    rw [level,dif_pos ex]; exact group_unique C ex.choose_spec.1 le_rfl ex.choose_spec.2 g
  have outerPhi : potential C (u+4)=8*(n:ℤ)-(GridBands.length C.v n:ℤ) := by simp [potential,idx,u]
  rw [ef,zero,outerPhi] at costB
  rw [ea,zero,show potential C u=(GridBands.length C.v n:ℤ) from center_potential C le_rfl] at costA
  dsimp only [u] at costA
  exact ⟨a,b,rfl,no,pure,outerB,by omega,by omega⟩

end
end HiddenDegree.LadderPhases
