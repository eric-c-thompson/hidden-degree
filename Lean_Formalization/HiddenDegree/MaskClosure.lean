import HiddenDegree.FiniteEnumeration

/-! Section 5, second recurrence. A block collects all legal paths inside
one mask. Transitions between blocks strictly increase the numerical mask,
so the masks may be processed in increasing order. -/
namespace HiddenDegree.Enumeration
open Walk

theorem next_mask_mono (ε : Nat) (s : State) (j : Nat) :
    s.mask ≤ (next ε s j).mask := Nat.le_trans Nat.left_le_or Nat.left_le_or

theorem follow_mask_mono (ε : Nat) (s : State) (js : List Nat) :
    s.mask ≤ (follow ε s js).mask := by
  induction js generalizing s with
  | nil => exact Nat.le_refl _
  | cons j js ih => exact Nat.le_trans (next_mask_mono _ _ _) (ih _)

theorem follow_append (ε : Nat) (s : State) (xs ys : List Nat) :
    follow ε s (xs ++ ys) = follow ε (follow ε s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons j js ih => exact ih _

theorem legal_append (ε M h : Nat) (xs ys : List Nat) :
    Legal ε M h (xs ++ ys) ↔ Legal ε M h xs ∧ Legal ε M (endpoint h xs) ys := by
  induction xs generalizing h with
  | nil => simp [Legal, endpoint]
  | cons j js ih => simp [Legal, ih, endpoint, and_assoc]

/-- Equality of the endpoint masks guarantees that every intermediate mask
in the block is the same. -/
theorem constant_mask_prefix {ε : Nat} {s : State} (xs ys : List Nat)
    (he : (follow ε s (xs ++ ys)).mask = s.mask) :
    (follow ε s xs).mask = s.mask := by
  rw [follow_append] at he
  have h₁ := follow_mask_mono ε s xs
  have h₂ := follow_mask_mono ε (follow ε s xs) ys
  omega

/-- Directed reachability by alternating arbitrary within-mask paths with
single strict-mask relaxations. State equality includes the accumulated
cost, so the characterization retains every achievable cost. -/
inductive MaskBlocks (ε M : Nat) : State → State → Prop
  | close {s : State} (path : List Nat)
      (legal : Legal ε M s.height path) (same : (follow ε s path).mask = s.mask) :
      MaskBlocks ε M s (follow ε s path)
  | grow {s t : State} (path : List Nat) (j : Nat)
      (legal : Legal ε M s.height path) (same : (follow ε s path).mask = s.mask)
      (enter : Enabled ε M (follow ε s path).height j)
      (larger : s.mask < (next ε (follow ε s path) j).mask)
      (rest : MaskBlocks ε M (next ε (follow ε s path) j) t) :
      MaskBlocks ε M s t

private theorem prepend_same {ε M : Nat} {s t : State} {j : Nat}
    (enter : Enabled ε M s.height j) (same : (next ε s j).mask = s.mask)
    (more : MaskBlocks ε M (next ε s j) t) : MaskBlocks ε M s t := by
  cases more with
  | close path legal eq =>
    exact .close (j :: path) ⟨enter,legal⟩ (eq.trans same)
  | grow path k legal eq enable strict rest =>
    exact .grow (j :: path) k ⟨enter,legal⟩ (eq.trans same) enable (same ▸ strict) rest

theorem maskBlocks_iff (ε M : Nat) (s t : State) :
    MaskBlocks ε M s t ↔ ∃ path, Legal ε M s.height path ∧ follow ε s path = t := by
  constructor
  · intro blocks
    induction blocks with
    | close path legal _ => exact ⟨path,legal,rfl⟩
    | @grow s t path j legal _ enable _ _ ih =>
      obtain ⟨xs,hx,he⟩ := ih
      refine ⟨path ++ j :: xs, (legal_append ..).mpr ⟨legal, ?_⟩, ?_⟩
      · rw [← follow_endpoint ε s path]
        exact ⟨enable,hx⟩
      · rw [follow_append]
        exact he
  · rintro ⟨path,legal,rfl⟩
    induction path generalizing s with
    | nil => exact .close [] trivial rfl
    | cons j js ih =>
      have more := ih (next ε s j) legal.2
      by_cases eq : (next ε s j).mask = s.mask
      · exact prepend_same legal.1 eq more
      · have hle := next_mask_mono ε s j
        exact .grow [] j trivial rfl legal.1 (by change s.mask < (next ε s j).mask; omega) more

/-- The upward-cost phase algorithm and length-cost prefix enumeration
order any two candidate completed walks in the same way. -/
theorem terminal_cost_order {ε : Nat} (he : ε ≤ 1) {xs ys : List Nat}
    (hx : endpoint 0 xs = 1 - ε) (hy : endpoint 0 ys = 1 - ε) :
    length 0 xs ≤ length 0 ys ↔ upward 0 xs ≤ upward 0 ys := by
  have hx' := terminal_degree_upward he hx
  have hy' := terminal_degree_upward he hy
  omega

theorem maskBlocks_eq_prefix_recurrence (ε M : Nat) (s t : State) :
    MaskBlocks ε M s t ↔ ∃ k, t ∈ states ε M s k := by
  rw [maskBlocks_iff]
  constructor
  · rintro ⟨xs,hx,he⟩
    exact ⟨xs.length, (states_iff ..).mpr ⟨xs,rfl,hx,he⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨xs,_,hx,he⟩ := (states_iff ..).mp hk
    exact ⟨xs,hx,he⟩

end HiddenDegree.Enumeration
