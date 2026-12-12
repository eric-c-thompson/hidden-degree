import HiddenDegree.Parity

/-! In the converse argument of Proposition 2.1, a rising unit starts an
interval and a falling unit closes one. Output levels are numbered in
increasing order. The two endpoint multisets record all simultaneous events. -/
namespace HiddenDegree.CriticalMatching
open Walk

def nextLive (i : Nat) (active : List Nat) (j : Nat) : List Nat :=
  List.replicate (j-active.length) i ++ active.drop (active.length-j)

def closedAt (i : Nat) (active : List Nat) (j : Nat) : List (Nat × Nat) :=
  (active.take (active.length-j)).map (fun birth => (birth,i))

theorem nextLive_length (i : Nat) (active : List Nat) (j : Nat) :
    (nextLive i active j).length = j := by simp [nextLive]; omega

theorem closedAt_length (i : Nat) (active : List Nat) (j : Nat) :
    (closedAt i active j).length = active.length-j := by simp [closedAt]

def matchEvents (i : Nat) (active : List Nat) : List Nat → List Nat × List (Nat × Nat)
  | [] => (active, [])
  | j :: js =>
    let result := matchEvents (i+1) (nextLive i active j) js
    (result.1, closedAt i active j ++ result.2)

def birthLevels (i h : Nat) : List Nat → List Nat
  | [] => []
  | j :: js => List.replicate (j-h) i ++ birthLevels (i+1) j js

def deathLevels (i h : Nat) : List Nat → List Nat
  | [] => []
  | j :: js => List.replicate (h-j) i ++ deathLevels (i+1) j js

theorem final_height (i : Nat) (active js : List Nat) :
    (matchEvents i active js).1.length = endpoint active.length js := by
  induction js generalizing i active with
  | nil => rfl
  | cons j js ih => simp [matchEvents, ih, nextLive_length, endpoint]

theorem counted_events (i : Nat) (active js : List Nat) :
    (matchEvents i active js).1.length + 2*(matchEvents i active js).2.length =
      active.length + length active.length js := by
  induction js generalizing i active with
  | nil => simp [matchEvents, length]
  | cons j js ih =>
    have H := ih (i+1) (nextLive i active j)
    rw [nextLive_length] at H
    simp only [matchEvents, List.length_append, closedAt_length, length, distance]
    omega

theorem birth_counts (i : Nat) (active js : List Nat) (t : Nat) :
    (matchEvents i active js).1.count t + ((matchEvents i active js).2.map Prod.fst).count t =
      active.count t + (birthLevels i active.length js).count t := by
  induction js generalizing i active with
  | nil => simp [matchEvents, birthLevels]
  | cons j js ih =>
    have H := ih (i+1) (nextLive i active j)
    rw [nextLive_length] at H
    have split := congrArg (List.count t) (List.take_append_drop (active.length-j) active)
    simp only [List.count_append] at split
    simp only [nextLive, List.count_append] at H
    simp [matchEvents, nextLive, closedAt, birthLevels, List.map_map, Function.comp_def]
    omega

theorem death_levels (i : Nat) (active js : List Nat) :
    (matchEvents i active js).2.map Prod.snd = deathLevels i active.length js := by
  induction js generalizing i active with
  | nil => rfl
  | cons j js ih =>
    simp [matchEvents, deathLevels, closedAt, List.map_map, Function.comp_def,
      List.map_const', ih, nextLive_length]

theorem intervals_strict (i : Nat) (active js : List Nat) (before : ∀ x ∈ active, x < i) :
    ∀ p ∈ (matchEvents i active js).2, p.1 < p.2 := by
  induction js generalizing i active with
  | nil => simp [matchEvents]
  | cons j js ih =>
    intro p hp
    rcases List.mem_append.mp hp with here | later
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp here
      exact before x (List.mem_of_mem_take hx)
    · apply ih (i+1) (nextLive i active j) _ p later
      intro x hx
      rcases List.mem_append.mp hx with new | old
      · have := List.eq_of_mem_replicate new; omega
      · have := before x (List.mem_of_mem_drop old); omega

/-- For any closed odd walk, intervals reproduce the births and deaths at
every level. Distinct neighboring *spatial* critical values can subsequently
be obtained by ordering these intervals by birth level. -/
theorem odd_matching {js : List Nat} (ha : OddAdmissible js) :
    ∃ ps : List (Nat × Nat),
      (∀ p ∈ ps, p.1 < p.2) ∧ 2*ps.length = length 0 js ∧
      (∀ t, (ps.map Prod.fst).count t = (birthLevels 0 0 js).count t) ∧
      ps.map Prod.snd = deathLevels 0 0 js := by
  let ps := (matchEvents 0 [] js).2
  have empty : (matchEvents 0 [] js).1 = [] :=
    List.length_eq_zero_iff.mp ((final_height 0 [] js).trans ha)
  exact ⟨ps, intervals_strict 0 [] js (by simp),
    by simpa [ps, empty] using counted_events 0 [] js,
    fun t => by simpa [ps, empty] using birth_counts 0 [] js t, death_levels 0 [] js⟩

def highLowValues (ps : List (Nat × Nat)) : List Nat := ps.flatMap fun p => [p.2,p.1]

def Alternates (down : Bool) : List Nat → Prop
  | [] | [_] => True
  | x :: y :: ys => (if down then y < x else x < y) ∧ Alternates (!down) (y :: ys)

theorem alternating_of_sorted (ps : List (Nat × Nat))
    (ordered : ps.Pairwise (fun p q => p.1 ≤ q.1)) (strict : ∀ p ∈ ps, p.1 < p.2) :
    Alternates true (highLowValues ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    have tail := ih (List.pairwise_cons.mp ordered).2
      (fun q hq => strict _ (List.mem_cons_of_mem _ hq))
    have hp := strict p (by simp)
    cases ps with
    | nil => exact ⟨hp,True.intro⟩
    | cons q qs =>
      have hq := strict q (by simp)
      have hle := (List.pairwise_cons.mp ordered).1 q (by simp)
      exact ⟨hp, Nat.lt_of_le_of_lt hle hq, tail⟩

/-- The reordering used for the inverse critical-value theorem preserves
repeated, non-neighboring values. Each adjacent comparison is strict. -/
theorem order_critical_values (ps : List (Nat × Nat)) (strict : ∀ p ∈ ps, p.1 < p.2) :
    ∃ qs, qs.Perm ps ∧ Alternates true (highLowValues qs) := by
  let cmp := fun (p q : Nat × Nat) => decide (p.1 ≤ q.1)
  have perm := List.mergeSort_perm ps cmp
  have sorted := List.sorted_mergeSort (le := cmp)
    (fun a b c hab hbc => by simp [cmp] at *; omega)
    (fun a b => by simp [cmp]; omega) ps
  refine ⟨_, perm, alternating_of_sorted _ ?_ (fun q hq => strict q (perm.mem_iff.mp hq))⟩
  simpa [cmp] using sorted

theorem event_levels_succ (i h : Nat) (js : List Nat) :
    birthLevels i (h+1) (js.map Nat.succ) = birthLevels i h js ∧
    deathLevels i (h+1) (js.map Nat.succ) = deathLevels i h js := by
  induction js generalizing i h with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨hb,hd⟩ := ih (i+1) k
    simp [birthLevels, deathLevels, hb, hd]

/-- Reserve one birth at the entry level. All remaining units pair off, even
when other extrema occur at exactly the same output level. -/
theorem even_matching {h : Nat} {js : List Nat} (ha : EvenAdmissible (h :: js)) :
    ∃ ps : List (Nat × Nat),
      (∀ p ∈ ps, p.1 < p.2) ∧ 1 + 2*ps.length = length 0 (h :: js) ∧
      (∀ t, (0 :: ps.map Prod.fst).count t = (birthLevels 0 0 (h :: js)).count t) ∧
      ps.map Prod.snd = deathLevels 0 0 (h :: js) := by
  have hpos := ha.2 h (by simp)
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨ds, rfl⟩ : ∃ ds : List Nat, js = ds.map Nat.succ := by
      refine ⟨js.map Nat.pred, ?_⟩
      rw [List.map_map]
      exact (List.map_id js).symm.trans (List.map_congr_left (by
        intro x hx
        have := ha.2 x (List.mem_cons_of_mem _ hx)
        simp; omega))
    have he := ha.1
    change endpoint (h+1) (ds.map Nat.succ) = 1 at he
    rw [endpoint_succ] at he
    let initialBirths := List.replicate h 0
    let ps := (matchEvents 1 initialBirths ds).2
    have sz : initialBirths.length = h := by simp [initialBirths]
    have done : (matchEvents 1 initialBirths ds).1 = [] := by
      apply List.length_eq_zero_iff.mp
      rw [final_height, sz]
      omega
    obtain ⟨bs, es⟩ := event_levels_succ 1 h ds
    refine ⟨ps, intervals_strict 1 initialBirths ds (by simp [initialBirths]), ?_, ?_, ?_⟩
    · have H := counted_events 1 initialBirths ds
      rw [done, sz] at H
      simp only [List.length_nil, Nat.zero_add] at H
      simp only [length, length_succ, distance, Nat.zero_sub, Nat.sub_zero, Nat.zero_add]
      change 1+2*(matchEvents 1 initialBirths ds).2.length = _
      omega
    · intro t
      have H := birth_counts 1 initialBirths ds t
      rw [done, sz] at H
      simp only [birthLevels, Nat.sub_zero, Nat.zero_add, bs, List.replicate_succ,
        List.cons_append, List.count_cons, List.count_append]
      simp only [List.count_nil, Nat.zero_add] at H
      change (ps.map Prod.fst).count t = (List.replicate h 0).count t +
        (birthLevels 1 h ds).count t at H
      omega
    · simpa [ps, deathLevels, sz, es] using death_levels 1 initialBirths ds

end HiddenDegree.CriticalMatching
