import HiddenDegree.Walk

/-! The parity lift of Section 5 preserves every feasible walk length up to
one. Here labels are actual counts, without odd normalization. -/

namespace HiddenDegree.Walk

def liftLabels (S : List Nat) := 0 :: 1 :: S.map Nat.succ

def liftWalk (hs : List Nat) := 1 :: hs.map Nat.succ

theorem endpoint_succ (h : Nat) (hs : List Nat) :
    endpoint (h+1) (hs.map Nat.succ) = endpoint h hs + 1 := by
  induction hs generalizing h with
  | nil => rfl
  | cons k ks ih => exact ih k

theorem length_succ (h : Nat) (hs : List Nat) :
    length (h+1) (hs.map Nat.succ) = length h hs := by
  induction hs generalizing h with
  | nil => rfl
  | cons k ks ih => simp [length, distance, ih]

theorem emissions_succ (h : Nat) (hs : List Nat) :
    emissions 0 (h+1) (hs.map Nat.succ) = (emissions 1 h hs).map Nat.succ := by
  induction hs generalizing h with
  | nil => simp [emissions]; omega
  | cons k ks ih =>
    simp only [List.map_cons, emissions, ih, List.cons.injEq]
    exact ⟨by omega, by omega, True.intro⟩

theorem lift_length (hs : List Nat) : length 0 (liftWalk hs) = 1 + length 0 hs := by
  change 1 + length (0+1) (hs.map Nat.succ) = _
  rw [length_succ]

theorem lift_emissions (hs : List Nat) :
    emissions 0 0 (liftWalk hs) = liftLabels (emissions 1 0 hs) := by
  change 0 :: 1 :: emissions 0 (0+1) (hs.map Nat.succ) = _
  rw [emissions_succ]; rfl

theorem lift_admissible (hs : List Nat) : EvenAdmissible (liftWalk hs) ↔ OddAdmissible hs := by
  change (endpoint (0+1) (hs.map Nat.succ) = 1 ∧
    ∀ k ∈ 1 :: hs.map Nat.succ, 0 < k) ↔ endpoint 0 hs = 0
  rw [endpoint_succ]
  constructor
  · intro h; omega
  · intro h
    refine ⟨by omega, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · decide
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
      omega

theorem positive_tail (h : Nat) (hs : List Nat) (hh : 0 < h)
    (hp : ∀ k ∈ hs, 0 < k) : ∀ n ∈ emissions 0 h hs, 2 ≤ n := by
  induction hs generalizing h with
  | nil => intro n hn; simp [emissions] at hn; omega
  | cons k ks ih =>
    have hk := hp k (by simp)
    intro n hn
    rcases List.mem_cons.mp hn with e | hn
    · omega
    rcases List.mem_cons.mp hn with e | hn
    · omega
    exact ih k hk (fun j hj => hp j (by simp [hj])) n hn

theorem every_even_emitting_one_is_lift {ks : List Nat} (ha : EvenAdmissible ks)
    (hone : 1 ∈ emissions 0 0 ks) : ∃ hs, ks = liftWalk hs := by
  cases ks with
  | nil => simp [emissions] at hone
  | cons h ls =>
    have hh := ha.2 h (by simp)
    have hp : ∀ k ∈ ls, 0 < k := fun k hk => ha.2 k (by simp [hk])
    have eq : h = 1 := by
      simp [emissions] at hone
      rcases hone with e | hm
      · omega
      · have := positive_tail h ls hh hp 1 hm; omega
    subst h
    refine ⟨ls.map Nat.pred, ?_⟩
    unfold liftWalk
    congr 1
    rw [List.map_map]
    exact (List.map_id ls).symm.trans (List.map_congr_left (by
      intro a hmem
      have := hp a hmem
      simp; omega))

def HasOddLength (S : List Nat) (l : Nat) : Prop :=
  ∃ hs, OddAdmissible hs ∧ length 0 hs = l ∧ ∀ n, n ∈ emissions 1 0 hs ↔ n ∈ S

def HasEvenLength (S : List Nat) (l : Nat) : Prop :=
  ∃ hs, EvenAdmissible hs ∧ length 0 hs = l ∧ ∀ n, n ∈ emissions 0 0 hs ↔ n ∈ S

theorem odd_emissions_pos (h : Nat) (hs : List Nat) (n : Nat) (hn : n ∈ emissions 1 h hs) :
    0 < n := by
  rw [emissions_shift] at hn
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hn
  omega

/-- Exact equivalence of feasible costs immediately gives the one-unit shift
in their minima. Positive labels are the natural domain of the odd lift. -/
theorem parity_lift (S : List Nat) (hpos : ∀ n ∈ S, 0 < n) (l : Nat) :
    HasEvenLength (liftLabels S) l ↔ ∃ k, HasOddLength S k ∧ l = 1 + k := by
  constructor
  · rintro ⟨ws, ha, hw, hsupport⟩
    obtain ⟨hs, rfl⟩ := every_even_emitting_one_is_lift ha
      ((hsupport 1).mpr (by simp [liftLabels]))
    refine ⟨_, ⟨hs, (lift_admissible hs).mp ha, rfl, ?_⟩, hw.symm.trans (lift_length hs)⟩
    intro n
    by_cases hn : n = 0
    · subst n
      exact ⟨fun h => False.elim (by have := odd_emissions_pos 0 hs 0 h; omega),
        fun h => False.elim (by have := hpos 0 h; omega)⟩
    · have H := hsupport (n+1)
      simpa [lift_emissions, liftLabels, hn, Nat.succ_eq_add_one] using H
  · rintro ⟨k, ⟨hs, ha, hk, H⟩, rfl⟩
    refine ⟨liftWalk hs, (lift_admissible hs).mpr ha, by rw [lift_length, hk], ?_⟩
    intro n
    simp only [lift_emissions, liftLabels, List.mem_cons, List.mem_map, H]

end HiddenDegree.Walk
