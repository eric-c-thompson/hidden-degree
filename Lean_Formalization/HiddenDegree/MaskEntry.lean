import HiddenDegree.TerminalBudgets

namespace HiddenDegree.Enumeration
open Walk

/-- The even program starts one nonempty trace for each positive first
height. Its initial cost is that height and it has emitted 0, j and 2j. -/
def evenSeed (j : Nat) : State := ⟨j, (1 ||| 2^j) ||| 2^(2*j), j⟩

theorem even_seed_eq (j : Nat) : next 0 (initial 0) j=evenSeed j := by
  simp [next,initial,evenSeed,distance]

theorem even_separate_entries {M : Nat} (t : State) :
    MaskBlocks 0 M (initial 0) t ↔ t=initial 0 ∨
      ∃ j,0<j ∧ 2*j≤M ∧ MaskBlocks 0 M (evenSeed j) t := by
  rw [maskBlocks_iff]
  constructor
  · rintro ⟨path,ok,rfl⟩
    cases path with
    | nil => exact Or.inl rfl
    | cons j js =>
      have edge := ok.1
      change Enabled 0 M 0 j at edge
      unfold Enabled at edge
      refine Or.inr ⟨j,by omega,by omega,(maskBlocks_iff ..).mpr ⟨js,ok.2,?_⟩⟩
      rw [follow,even_seed_eq]
  · rintro (rfl | ⟨j,pos,cap,tail⟩)
    · exact ⟨[],trivial,rfl⟩
    · obtain ⟨js,ok,eq⟩ := (maskBlocks_iff ..).mp tail
      refine ⟨j::js,⟨?_,ok⟩,?_⟩
      · change Enabled 0 M 0 j
        exact ⟨by omega,by omega,Or.inr pos⟩
      · rwa [follow,even_seed_eq]

/-- For a fixed height and mask, keeping a cheapest arrival loses no
continuation. The cost difference is preserved on every common suffix. -/
theorem suffix_dominance {ε M : Nat} {s t : State}
    (height : s.height=t.height) (bits : s.mask=t.mask) (cheaper : s.cost≤t.cost)
    (xs : List Nat) (valid : Legal ε M t.height xs) :
    Legal ε M s.height xs ∧
      (follow ε s xs).height=(follow ε t xs).height ∧
      (follow ε s xs).mask=(follow ε t xs).mask ∧
      (follow ε s xs).cost≤(follow ε t xs).cost ∧
      (follow ε t xs).cost-(follow ε s xs).cost=t.cost-s.cost := by
  have same (u v : State) (h : u.height=v.height) (b : u.mask=v.mask) (ys : List Nat) :
      (follow ε u ys).mask=(follow ε v ys).mask := by
    induction ys generalizing u v with
    | nil => exact b
    | cons j js ih =>
      exact ih (next ε u j) (next ε v j) rfl (by simp only [next,h,b])
  rw [height,follow_endpoint,follow_endpoint,height,follow_cost,follow_cost,height]
  exact ⟨valid,rfl,same s t height bits xs,by omega,by omega⟩

end HiddenDegree.Enumeration
