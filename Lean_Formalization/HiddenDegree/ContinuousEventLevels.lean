import HiddenDegree.LocalFiberTriple
import HiddenDegree.TurningPointMinimum
import HiddenDegree.PolynomialSweep
import Batteries.Tactic.OpenPrivate

/-! The level-by-level argument in the proof of Proposition 2.2. -/
namespace HiddenDegree.ContinuousTurns
open ContinuousBranches EventSides CriticalLevels BranchProfile PolynomialFibers Walk Set
open private separates from HiddenDegree.PolynomialMidpoint
open private sum_filter from HiddenDegree.LocalFiberTriple
noncomputable section
open scoped Classical

def lowTurns (T : Finset ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  T.filter (fun x => f x = c ∧ IsLocalMin f x)

def highTurns (T : Finset ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  T.filter (fun x => f x = c ∧ IsLocalMax f x)

def regularCount (f : ℝ → ℝ) (c : ℝ) :=
  {x | f x = c ∧ ¬IsLocalExtr f x}.ncard

variable {f : ℝ → ℝ} {T : Finset ℝ}

theorem finite_at_level (cont : Continuous f) (tails : DivergentTails f)
    (turns : ∀ x, x ∈ T ↔ IsLocalExtr f x) (c : ℝ) : {x | f x = c}.Finite := by
  let xs := T.sort (· ≤ ·)
  have gaps : OnGaps f xs := on_gaps cont (by
    intro x hx
    simpa only [xs, Finset.mem_sort] using (turns x).mpr hx)
  exact (global_profile cont tails (Finset.sort_sorted_lt T) gaps c).1

private theorem at_level (cont : Continuous f) (tails : DivergentTails f)
    (turns : ∀ x, x ∈ T ↔ IsLocalExtr f x) (c : ℝ) :
    (lowTurns T f c).card + (highTurns T f c).card = (T.filter (fun x => f x = c)).card := by
  have sep := exclusive_of_finite f (finite_at_level cont tails turns)
  have disj : Disjoint (lowTurns T f c) (highTurns T f c) := by
    refine Finset.disjoint_left.mpr (fun x a b => ?_)
    exact sep x ⟨(Finset.mem_filter.mp a).2.2, (Finset.mem_filter.mp b).2.2⟩
  have eq : lowTurns T f c ∪ highTurns T f c = T.filter (fun x => f x = c) := by
    ext x
    simp only [lowTurns, highTurns, Finset.mem_union, Finset.mem_filter]
    constructor
    · tauto
    · rintro ⟨mem, hit⟩
      exact ((turns x).mp mem).imp (fun low => ⟨mem, hit, low⟩) (fun high => ⟨mem, hit, high⟩)
  rw [← Finset.card_union_of_disjoint disj, eq]

private theorem split_counts (cont : Continuous f) (tails : DivergentTails f)
    (turns : ∀ x, x ∈ T ↔ IsLocalExtr f x) (c : ℝ) :
    counts f c = regularCount f c + (lowTurns T f c).card + (highTurns T f c).card := by
  let A := T.filter (fun x => f x = c)
  have sub : (A : Set ℝ) ⊆ {x | f x = c} := fun _ h => (Finset.mem_filter.mp h).2
  have eq : {x | f x = c} \ (A : Set ℝ) = {x | f x = c ∧ ¬IsLocalExtr f x} := by
    ext x
    simp only [A, Set.mem_diff, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, turns]
    tauto
  have card := Set.ncard_diff_add_ncard_of_subset sub (finite_at_level cont tails turns c)
  rw [eq, Set.ncard_coe_finset] at card
  rw [Nat.add_assoc, at_level cont tails turns]
  exact card.symm

/-- Each genuine turn contributes on its own side, including coincident
turning levels. All nonturning preimages contribute once on each side. -/
theorem local_counts (cont : Continuous f) (tails : DivergentTails f)
    (turns : ∀ x, x ∈ T ↔ IsLocalExtr f x) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Ioo (c-δ) c, ∀ r ∈ Ioo c (c+δ),
      counts f l = regularCount f c + 2*(highTurns T f c).card ∧
      counts f c = regularCount f c + (lowTurns T f c).card + (highTurns T f c).card ∧
      counts f r = regularCount f c + 2*(lowTurns T f c).card := by
  obtain ⟨δ, pos, sep⟩ := separates (T.image f) c
  refine ⟨δ, pos, ?_⟩
  intro l hl r hr
  let xs := T.sort (· ≤ ·)
  have order : xs.Pairwise (· < ·) := Finset.sort_sorted_lt _
  have mem (x) : x ∈ xs ↔ x ∈ T := Finset.mem_sort ..
  have gaps : OnGaps f xs := on_gaps cont (fun x h => (mem x).mpr ((turns x).mpr h))
  have iso (x) (hx : x ∈ xs) : OutsideOrCenter l c r (f x) := by
    rcases sep _ (Finset.mem_image.mpr ⟨x, (mem x).mp hx, rfl⟩) with e | h
    · exact Or.inr (Or.inl e)
    · rcases le_or_gt (f x) c with le | gt
      · rw [abs_of_nonpos (sub_nonpos.mpr le)] at h
        exact Or.inl (by linarith [hl.1])
      · rw [abs_of_nonneg (sub_nonneg.mpr gt.le)] at h
        exact Or.inr (Or.inr (by linarith [hr.2]))
  obtain ⟨L, _, left⟩ := profile_beyond cont tails order gaps l
  obtain ⟨M, mp, middle⟩ := profile_beyond cont tails order gaps c
  obtain ⟨R, _, right⟩ := profile_beyond cont tails order gaps r
  obtain ⟨A, far⟩ := tails (|l| + |r| + 1)
  obtain ⟨K, bound⟩ := (T.image abs).finite_toSet.bddAbove
  obtain ⟨B, big⟩ := exists_gt (max K (max A (max L (max M R))))
  simp only [max_lt_iff] at big
  obtain ⟨kb, ab, lb, mb, rb⟩ := big
  have bp := mp.trans mb
  have inside (x) (hx : x ∈ xs) : x ∈ Ioo (-B) B :=
    abs_lt.mp (lt_of_le_of_lt (bound (Finset.mem_image.mpr ⟨x, (mem x).mp hx, rfl⟩)) kb)
  have outside (x : ℝ) (hx : |x| = B) : OutsideOrCenter l c r (f x) ∧ f x ≠ c := by
    have h := far x (by rw [hx]; exact ab.le)
    have ext : f x < l ∨ r < f x := by
      rcases le_or_gt 0 (f x) with up | down
      · rw [abs_of_nonneg up] at h
        exact Or.inr (by linarith [le_abs_self r, abs_nonneg l])
      · rw [abs_of_neg down] at h
        exact Or.inl (by linarith [neg_le_abs l, abs_nonneg r])
    exact ⟨ext.imp_right Or.inr, by rcases ext with h|h <;> linarith [hl.2,hr.1]⟩
  obtain ⟨ol, nl⟩ := outside (-B) (by rw [abs_neg, abs_of_pos bp])
  obtain ⟨or', nr⟩ := outside B (abs_of_pos bp)
  have sep' := exclusive_of_finite f (finite_at_level cont tails turns)
  obtain ⟨a,b,d⟩ := trace_three_for f sep' hl.2 hr.1 xs (by linarith : -B < B) order
    inside (fun x h => (turns x).mp ((mem x).mp h)) iso ol or'
    (fun h => (nl h).elim) (fun h => (nr h).elim) (fun u v _ uv _ => gaps u v uv)
  have lo : (xs.map (minHit f c)).sum = (lowTurns T f c).card := by
    unfold minHit lowTurns
    rw [sum_filter xs (Finset.sort_nodup ..)]
    simp only [xs, Finset.sort_toFinset]
  have hi : (xs.map (maxHit f c)).sum = (highTurns T f c).card := by
    unfold maxHit highTurns
    rw [sum_filter xs (Finset.sort_nodup ..)]
    simp only [xs, Finset.sort_toFinset]
  simp only [lo, hi, minHit, maxHit, nl, nr, false_and, if_false, Nat.add_zero] at a b d
  have lc : counts f l = _ := left (-B) B (neg_le_neg lb.le) lb.le
  have mc : counts f c = _ := middle (-B) B (neg_le_neg mb.le) mb.le
  have rc : counts f r = _ := right (-B) B (neg_le_neg rb.le) rb.le
  have partition := split_counts cont tails turns c
  exact ⟨by omega, partition, by omega⟩

theorem midpoint_and_jump (cont : Continuous f) (tails : DivergentTails f)
    (turns : ∀ x, x ∈ T ↔ IsLocalExtr f x) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Ioo (c-δ) c, ∀ r ∈ Ioo c (c+δ),
      counts f l + counts f r = 2 * counts f c ∧
      Walk.distance (counts f l) (counts f r) = 2 * Walk.distance
        (lowTurns T f c).card (highTurns T f c).card := by
  obtain ⟨δ, pos, h⟩ := local_counts cont tails turns c
  refine ⟨δ, pos, ?_⟩
  intro l hl r hr
  obtain ⟨a, b, d⟩ := h l hl r hr
  unfold Walk.distance
  omega

theorem total_jump_charge (cont : Continuous f) (tails : DivergentTails f)
    (turns : ∀ x, x ∈ T ↔ IsLocalExtr f x) (levels : Finset ℝ) :
    (∑ c ∈ levels, Walk.distance (lowTurns T f c).card (highTurns T f c).card) ≤
      (∑ c ∈ levels, ((lowTurns T f c).card + (highTurns T f c).card)) ∧
    (∑ c ∈ levels, ((lowTurns T f c).card + (highTurns T f c).card)) ≤ T.card := by
  refine ⟨Finset.sum_le_sum (fun c _ => by unfold Walk.distance; omega), ?_⟩
  simp_rw [at_level cont tails turns]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_filter_le ..

theorem continuous_walk (cont : Continuous f) (tails : DivergentTails f)
    (turns : ∀ x, x ∈ T ↔ IsLocalExtr f x) :
    ∃ xs : List Nat, (if Even (T.card+1) then EvenAdmissible xs else OddAdmissible xs) ∧
      (∀ n, n ∈ emissions (if Even (T.card+1) then 0 else 1) 0 xs ↔ n ∈ Set.range (counts f)) ∧
      Walk.length 0 xs ≤ T.card := by
  obtain ⟨p, degree, equal⟩ := realizing_continuous_map T cont tails turns
  have profile : counts f = fiberCount p := equal.trans (funext (fiberCount_eq_ncard p)).symm
  obtain ⟨xs, admissible, support, cost⟩ := PolynomialSweep.polynomial_to_walk p
  rw [degree] at admissible support cost
  refine ⟨xs, admissible, ?_, by omega⟩
  intro n
  rw [profile]
  exact (support n).trans (mem_spectrum p n)

end
end HiddenDegree.ContinuousTurns
