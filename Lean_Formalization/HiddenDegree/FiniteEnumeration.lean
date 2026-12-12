import HiddenDegree.Walk

/-! Section 5. An emitted-label mask only grows. The exact-step recurrence
below enumerates states with multiplicity, retaining their costs. Membership
in its output is independent of repetitions in that list. -/
namespace HiddenDegree.Enumeration
open Walk

structure State where
  height : Nat
  mask : Nat
  cost : Nat
  deriving DecidableEq, Repr

def initial (ε : Nat) : State := ⟨0, 2^ε, 0⟩

def next (ε : Nat) (s : State) (j : Nat) : State :=
  ⟨j, (s.mask ||| 2^(ε+s.height+j)) ||| 2^(ε+2*j), s.cost + distance s.height j⟩

def follow (ε : Nat) (s : State) : List Nat → State
  | [] => s
  | j :: js => follow ε (next ε s j) js

theorem next_mask (ε : Nat) (s : State) (j a : Nat) :
    (next ε s j).mask.testBit a = true ↔
      s.mask.testBit a = true ∨ a = ε + s.height + j ∨ a = ε + 2*j := by
  simp only [next, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  grind

theorem follow_endpoint (ε : Nat) (s : State) (js : List Nat) :
    (follow ε s js).height = endpoint s.height js := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih => exact ih (next ε s j)

theorem follow_cost (ε : Nat) (s : State) (js : List Nat) :
    (follow ε s js).cost = s.cost + length s.height js := by
  induction js generalizing s with
  | nil => simp [follow, length]
  | cons j js ih => simp [follow, ih, next, length, Nat.add_assoc]

theorem follow_mask (ε : Nat) (s : State) (js : List Nat) (a : Nat)
    (hc : s.mask.testBit (ε + 2*s.height) = true) :
    (follow ε s js).mask.testBit a = true ↔
      s.mask.testBit a = true ∨ a ∈ emissions ε s.height js := by
  induction js generalizing s with
  | nil =>
    simp only [follow, emissions, List.mem_singleton]
    exact ⟨Or.inl, fun h => h.elim id (fun e => e ▸ hc)⟩
  | cons j js ih =>
    have present : (next ε s j).mask.testBit (ε + 2*j) = true :=
      (next_mask ..).mpr (Or.inr (Or.inr rfl))
    rw [follow, ih _ present, next_mask]
    simp only [emissions, List.mem_cons, next]
    have vertex := vertex_emission ε j js
    grind

theorem initial_run_mask (ε : Nat) (js : List Nat) (a : Nat) :
    (follow ε (initial ε) js).mask.testBit a = true ↔ a ∈ emissions ε 0 js := by
  rw [follow_mask (hc := by simp [initial])]
  simp only [initial, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro (rfl | ha)
    · simpa using vertex_emission ε 0 js
    · exact ha
  · exact Or.inr

/-- This is the guard for a nonstationary prefix. ε=0 is the even type
and ε=1 the odd type. The intended cap is at least the initial label. -/
def Enabled (ε M h j : Nat) : Prop :=
  ε + 2*j ≤ M ∧ j ≠ h ∧ (ε ≠ 0 ∨ 0 < j)

instance (ε M h j : Nat) : Decidable (Enabled ε M h j) := by
  unfold Enabled; infer_instance

def Legal (ε M : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | h, j :: js => Enabled ε M h j ∧ Legal ε M j js

def Nonstationary : Nat → List Nat → Prop
  | _, [] => True
  | h, j :: js => h ≠ j ∧ Nonstationary j js

theorem legal_iff {ε M h : Nat} (hs : ε + 2*h ≤ M) (js : List Nat) :
    Legal ε M h js ↔ Nonstationary h js ∧ (ε = 0 → ∀ k ∈ js, 0 < k) ∧
      ∀ n ∈ emissions ε h js, n ≤ M := by
  induction js generalizing h with
  | nil => simp [Legal, Nonstationary, emissions, hs]
  | cons j js ih =>
    constructor
    · rintro ⟨⟨hj, hn, hp⟩, ht⟩
      obtain ⟨hsteps, hpos, hcap⟩ := (ih hj).mp ht
      refine ⟨⟨Ne.symm hn, hsteps⟩, ?_, ?_⟩
      · intro he k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hp.resolve_left (by simp [he])
        · exact hpos he k hk
      · intro n hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hs
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · exact hcap n hm
    · rintro ⟨⟨hn, hsteps⟩, hpos, hcap⟩
      have tailcap : ∀ n ∈ emissions ε j js, n ≤ M :=
        fun n hm => hcap n (by simp [emissions, hm])
      have hj := tailcap _ (vertex_emission ε j js)
      refine ⟨⟨hj, Ne.symm hn, ?_⟩, (ih hj).mpr ⟨hsteps, ?_, tailcap⟩⟩
      · by_cases e : ε = 0
        · exact Or.inr (hpos e _ (by simp))
        · exact Or.inl e
      · exact fun e n hm => hpos e n (by simp [hm])

def states (ε M : Nat) (s : State) : Nat → List State
  | 0 => [s]
  | t+1 => ((List.range (M/2+1)).filter (fun j => decide (Enabled ε M s.height j))).flatMap
      (fun j => states ε M (next ε s j) t)

theorem states_iff (ε M : Nat) (s out : State) (t : Nat) :
    out ∈ states ε M s t ↔ ∃ js, js.length = t ∧ Legal ε M s.height js ∧ follow ε s js = out := by
  induction t generalizing s with
  | zero => simp [states, Legal, follow, eq_comm]
  | succ t ih =>
    simp only [states, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨j, ⟨_, hj⟩, js, ht, hl, he⟩
      exact ⟨j :: js, by simp [ht], ⟨hj, hl⟩, he⟩
    · rintro ⟨js, ht, hl, he⟩
      cases js with
      | nil => simp at ht
      | cons j js =>
        have bound := hl.1.1
        exact ⟨j, ⟨by omega, hl.1⟩, js, by simpa using ht, hl.2, he⟩

/-- Terminal-state equivalence for both parities, every step count and every
cap admitting the initial label. An optional target spectrum can be tested
by comparing its characteristic function to the bits of the resulting mask. -/
theorem terminal_iff (ε M k cost : Nat) (labels : Nat → Prop) :
    (∃ s ∈ states ε M (initial ε) k, s.height = 1-ε ∧ s.cost = cost ∧
      ∀ n, s.mask.testBit n = true ↔ labels n) ↔
    ∃ js, js.length = k ∧ Legal ε M 0 js ∧ endpoint 0 js = 1-ε ∧
      length 0 js = cost ∧ ∀ n, n ∈ emissions ε 0 js ↔ labels n := by
  constructor
  · rintro ⟨s, hs, ht, hc, hm⟩
    obtain ⟨js, hk, hl, rfl⟩ := (states_iff ..).mp hs
    exact ⟨js, hk, hl, (follow_endpoint ..).symm.trans ht,
      by simpa [follow_cost, initial] using hc,
      fun n => (initial_run_mask ε js n).symm.trans (hm n)⟩
  · rintro ⟨js, hk, hl, ht, hc, hm⟩
    exact ⟨_, (states_iff ..).mpr ⟨js, hk, hl, rfl⟩,
      (follow_endpoint ..).trans ht, by simpa [follow_cost, initial] using hc,
      fun n => (initial_run_mask ε js n).trans (hm n)⟩

def upward : Nat → List Nat → Nat
  | _, [] => 0
  | h, j :: js => (j-h) + upward j js

theorem cost_upward (h : Nat) (js : List Nat) :
    length h js + endpoint h js = 2 * upward h js + h := by
  induction js generalizing h with
  | nil => simp [length, endpoint, upward]
  | cons j js ih =>
    have := ih j
    simp only [length, endpoint, upward, distance]
    omega

theorem terminal_degree_upward {ε : Nat} (he : ε ≤ 1) {js : List Nat}
    (ht : endpoint 0 js = 1-ε) : 1 + length 0 js = 2 * upward 0 js + ε := by
  have := cost_upward 0 js
  omega

end HiddenDegree.Enumeration
