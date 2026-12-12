import HiddenDegree.TerminalBudgets

namespace HiddenDegree.Enumeration.ShortWitness
open Walk

/-- A trace realizing a given height and mask within an ascent budget. -/
def Good (ε M b j B : Nat) (xs : List Nat) :=
  Legal ε M 0 xs ∧ endpoint 0 xs=j ∧ (follow ε (initial ε) xs).mask=B ∧ upward 0 xs≤b

def tag (ε : Nat) (xs : List Nat) :=
  (endpoint 0 xs,(emissions ε 0 xs).toFinset.card)

/-- A repeated height and support size imply a repeated mask, since the
support can only increase. Deleting the interval does not raise cost. -/
theorem splice {ε M b j B : Nat} (u v r : List Nat)
    (eq : tag ε u=tag ε (u++v)) (full : Good ε M b j B ((u++v)++r)) :
    Good ε M b j B (u++r) := by
  have same : endpoint 0 u=endpoint 0 (u++v) := congrArg Prod.fst eq
  have count : (emissions ε 0 u).toFinset.card=(emissions ε 0 (u++v)).toFinset.card :=
    congrArg Prod.snd eq
  have inc : (emissions ε 0 u).toFinset ⊆ (emissions ε 0 (u++v)).toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr ((mem_emissions_append ..).mpr (Or.inl (List.mem_toFinset.mp ha)))
  have masks := Finset.eq_of_subset_of_card_le inc count.ge
  have em (a : Nat) : a∈emissions ε 0 u ↔ a∈emissions ε 0 (u++v) := by
    simpa only [List.mem_toFinset] using (Finset.ext_iff.mp masks a)
  obtain ⟨valid,last,bits,cost⟩ := full
  rw [legal_append,legal_append] at valid
  rw [endpoint_append] at last
  rw [upward_append,upward_append] at cost
  refine ⟨(legal_append ..).mpr ⟨valid.1.1,by rw [same]; exact valid.2⟩,
    by rwa [endpoint_append,same],?_,by rw [upward_append,same]; omega⟩
  rw [←bits]
  apply Nat.eq_of_testBit_eq
  intro a
  apply Bool.eq_iff_iff.mpr
  rw [initial_run_mask,initial_run_mask,mem_emissions_append,mem_emissions_append ε 0 a (u++v) r,em,same]

private theorem tag_distinct {ε M b j B : Nat} {xs : List Nat}
    (w : Good ε M b j B xs) (short : ∀ ys, Good ε M b j B ys → xs.length≤ys.length)
    (i k : Nat) (ik : i<k) (bound : k≤xs.length) :
    tag ε (xs.take i) ≠ tag ε (xs.take k) := by
  intro eq
  let u := xs.take i
  let v := (xs.take k).drop i
  let r := xs.drop k
  have prefixEq : u++v=xs.take k := by
    have h := List.take_append_drop i (xs.take k)
    simpa [u,v,List.take_take,min_eq_left ik.le,min_eq_right ik.le] using h
  have allEq : (u++v)++r=xs := by rw [prefixEq]; exact List.take_append_drop .. 
  have reduced := splice u v r (by rwa [prefixEq]) (show Good ε M b j B _ from allEq.symm ▸ w)
  have bad := short _ reduced
  simp only [u,r,List.length_append,List.length_take,List.length_drop] at bad
  omega

theorem bound {ε M b j B : Nat} (init : ε≤M) (w : Within ε M b j B) :
    ∃ xs, Good ε M b j B xs ∧ xs.length < (M/2+1)*(M+2) := by
  classical
  have existsLength : ∃ n, ∃ xs, Good ε M b j B xs ∧ xs.length=n := by
    obtain ⟨xs,ok⟩ := w
    exact ⟨_,xs,ok,rfl⟩
  obtain ⟨xs,run,size⟩ := Nat.find_spec existsLength
  have short (ys) (ok : Good ε M b j B ys) : xs.length≤ys.length :=
    size.trans_le (Nat.find_min' existsLength ⟨ys,ok,rfl⟩)
  have space (i : Nat) : (tag ε (xs.take i)).1≤M/2 ∧ (tag ε (xs.take i)).2≤M+1 := by
    have leg : Legal ε M 0 (xs.take i) :=
      ((legal_append ε M 0 (xs.take i) (xs.drop i)).mp (by simpa using run.1)).1
    have subset : (emissions ε 0 (xs.take i)).toFinset ⊆ Finset.range (M+1) := by
      intro a ha
      have cap := ((legal_iff (ε := ε) (h := 0) (by simpa using init) _).mp leg).2.2 a (List.mem_toFinset.mp ha)
      exact Finset.mem_range.mpr (by omega)
    have height := height_bound (show Within ε M (upward 0 (xs.take i)) (endpoint 0 (xs.take i))
      (follow ε (initial ε) (xs.take i)).mask from ⟨_,leg,rfl,rfl,le_rfl⟩)
    exact ⟨height,by simpa [tag] using Finset.card_le_card subset⟩
  let f : Fin (xs.length+1) → Fin (M/2+1) × Fin (M+2) := fun i =>
    (⟨(tag ε (xs.take i.val)).1,Nat.lt_succ_of_le (space i.val).1⟩,
     ⟨(tag ε (xs.take i.val)).2,Nat.lt_succ_of_le (space i.val).2⟩)
  have inj : Function.Injective f := by
    intro i k eq
    have same : tag ε (xs.take i.val)=tag ε (xs.take k.val) :=
      Prod.ext (congrArg (fun q => q.1.val) eq) (congrArg (fun q => q.2.val) eq)
    apply Fin.ext
    rcases lt_trichotomy i.val k.val with lt|equal|gt
    · exact False.elim (tag_distinct run short _ _ lt (by omega) same)
    · exact equal
    · exact False.elim (tag_distinct run short _ _ gt (by omega) same.symm)
  have n := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_prod] at n
  exact ⟨xs,run,n⟩

private theorem travel {ε M h : Nat} (xs : List Nat) (start : h≤M/2)
    (ok : Legal ε M h xs) : length h xs≤xs.length*(M/2) := by
  induction xs generalizing h with
  | nil => simp [length]
  | cons k xs ih =>
    have cap := ok.1.1
    have tail := ih (by omega) ok.2
    simp only [length,distance,List.length_cons,Nat.succ_mul]
    omega

theorem storage {ε M b j B : Nat} (init : ε≤M) (cap : M≤26) (w : Within ε M b j B) :
    ∃ xs,Good ε M b j B xs ∧ xs.length < 28*15 ∧ length 0 xs<2^16 ∧ upward 0 xs<2^16 := by
  obtain ⟨xs,run,steps⟩ := bound init w
  have maxSteps := Nat.mul_le_mul (show M/2+1≤14 by omega) (show M+2≤28 by omega)
  have cost := travel xs (Nat.zero_le _) run.1
  have lim := Nat.mul_le_mul (show xs.length≤391 by omega) (show M/2≤13 by omega)
  have identity := cost_upward 0 xs
  have height := height_bound w
  rw [run.2.1] at identity
  exact ⟨xs,run,by omega,by omega,by omega⟩

end HiddenDegree.Enumeration.ShortWitness
