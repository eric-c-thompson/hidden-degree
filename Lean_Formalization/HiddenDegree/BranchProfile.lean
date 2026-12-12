import HiddenDegree.CriticalLevels
import HiddenDegree.PolynomialTails

/-! Count every real fiber by splitting a bounded interval at its ordered
critical points. The endpoints of the enclosing interval are excluded. -/
namespace HiddenDegree.BranchProfile
open PolynomialFibers CriticalLevels
noncomputable section

def crossing (y a b : ℝ) : Nat :=
  if (a < y ∧ y < b) ∨ (b < y ∧ y < a) then 1 else 0

def traceCount (y a : ℝ) : List ℝ → ℝ → Nat
  | [], b => crossing y a b
  | c :: cs, b => crossing y a c + (if c = y then 1 else 0) + traceCount y c cs b

theorem ordered_branch_count (p : RealPolynomial) (y : ℝ) (xs : List ℝ) {u v : ℝ}
    (order : xs.Pairwise (· < ·)) (huv : u < v)
    (inside : ∀ x ∈ xs, u < x ∧ x < v)
    (covers : ∀ x, u < x → x < v → p.val.derivative.eval x = 0 → x ∈ xs) :
    (openFiber p u v y).card =
      traceCount y (p.val.eval u) (xs.map p.val.eval) (p.val.eval v) := by
  induction xs generalizing u with
  | nil =>
    apply count_on_branch p huv
    exact monotone_branch p _ _ (fun x hx hz => List.not_mem_nil (covers x hx.1 hx.2 hz))
  | cons x xs ih =>
    obtain ⟨ux,xv⟩ := inside x (by simp)
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    have mono := monotone_branch p u x (by
      intro t ht hz
      have mem := covers t ht.1 (ht.2.trans xv) hz
      rcases List.mem_cons.mp mem with eq | later
      · exact ht.2.ne eq
      · exact ht.2.asymm (first t later))
    have tail := ih rest xv (fun t ht => ⟨first t ht,(inside t (by simp [ht])).2⟩) (by
      intro t xt tv hz
      exact (List.mem_cons.mp (covers t (ux.trans xt) tv hz)).resolve_left xt.ne')
    rw [openFiber_split p ux xv, count_on_branch p ux mono, tail]
    rfl

def below (y t : ℝ) : ℤ := if t < y then 1 else 0
def eventWeight (y t : ℝ) : ℤ := if y < t then 0 else if y = t then 1 else 2

private theorem pair_balance {a h l y : ℝ} (ah : a < h) (lh : l < h) :
    (crossing y a h : ℤ) + (if h=y then 1 else 0) + crossing y h l +
        (if l=y then 1 else 0) + below y l =
      below y a + eventWeight y l - eventWeight y h := by
  rcases lt_trichotomy y h with yh | rfl | hy
  · by_cases ay : a < y <;> rcases lt_trichotomy l y with ly | rfl | yl <;>
      simp_all [crossing, below, eventWeight] <;> grind
  · simp [crossing,below,eventWeight,ah,lh,lh.not_gt,ah.not_gt,lh.ne,lh.ne']
  · have ay := ah.trans hy
    have ly := lh.trans hy
    simp [crossing,below,eventWeight,ay,ly,hy,ay.not_gt,ly.not_gt,hy.not_gt,
      hy.ne,hy.ne',ly.ne,ly.ne']

def peaksAndValleys (ps : List (ℝ × ℝ)) : List ℝ := ps.flatMap fun p => [p.2,p.1]

/-- The next peak lies above the previous valley. The final tail rises. -/
def orderedTurns (a b : ℝ) : List (ℝ × ℝ) → Prop
  | [] => a < b
  | p :: ps => a < p.2 ∧ p.1 < p.2 ∧ orderedTurns p.1 b ps

theorem trace_high_low (y a b : ℝ) (ps : List (ℝ × ℝ))
    (hb : y < b) (ordered : orderedTurns a b ps) :
    (traceCount y a (peaksAndValleys ps) b : ℤ) =
      below y a + (ps.map (fun p => eventWeight y p.1)).sum -
        (ps.map (fun p => eventWeight y p.2)).sum := by
  induction ps generalizing a with
  | nil =>
    simp only [peaksAndValleys,List.flatMap_nil,traceCount,List.map_nil,
      List.sum_nil,add_zero,sub_zero]
    simp [crossing,below,hb,hb.not_gt]
  | cons p ps ih =>
    obtain ⟨ah,lh,ordered⟩ := ordered
    have h := pair_balance (y := y) ah lh
    change (((crossing y a p.2 + (if p.2=y then 1 else 0) +
      (crossing y p.2 p.1 + (if p.1=y then 1 else 0) +
        traceCount y p.1 (peaksAndValleys ps) b) : Nat) : ℤ)) = _
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      List.map_cons,List.sum_cons, ih p.1 ordered]
    omega

theorem trace_initial_minimum (y a m b : ℝ) (ps : List (ℝ × ℝ))
    (ha : y < a) (hb : y < b) (ordered : orderedTurns m b ps) :
    (traceCount y a (m :: peaksAndValleys ps) b : ℤ) =
      eventWeight y m + (ps.map (fun p => eventWeight y p.1)).sum -
        (ps.map (fun p => eventWeight y p.2)).sum := by
  have he : (crossing y a m : ℤ) + (if m=y then 1 else 0) + below y m = eventWeight y m := by
    rcases lt_trichotomy m y with h | rfl | h <;>
      simp_all [crossing, below, eventWeight] <;> grind
  simp only [traceCount,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    trace_high_low y m b ps hb ordered]
  omega

end
end HiddenDegree.BranchProfile

namespace HiddenDegree.WalkRealization
open PolynomialFibers CriticalLevels Filter Set
noncomputable section

/-- Enclose one entire fiber and any prescribed finite set of spatial nodes,
with endpoint images beyond all prescribed ordinates on the correct tails. -/
theorem enclose_oriented_fiber (p : RealPolynomial) (positive : 0 ≤ p.val.leadingCoeff)
    (xs : List ℝ) (y : ℝ) (levels : Finset ℝ) :
    ∃ u v : ℝ, u < v ∧ (∀ x ∈ xs, u < x ∧ x < v) ∧ openFiber p u v y = fiber p y ∧
      (∀ t ∈ levels, if Even p.val.natDegree then t < p.val.eval u else p.val.eval u < t) ∧
      ∀ t ∈ levels, t < p.val.eval v := by
  classical
  let domain := insert (0:ℝ) (xs.toFinset ∪ fiber p y)
  obtain ⟨lo,hlo⟩ := domain.finite_toSet.bddBelow
  obtain ⟨hi,hhi⟩ := domain.finite_toSet.bddAbove
  obtain ⟨L,hL⟩ := levels.finite_toSet.bddBelow
  obtain ⟨H,hH⟩ := levels.finite_toSet.bddAbove
  obtain ⟨right,left⟩ := tails_of_nonnegative_leadingCoeff p positive
  obtain ⟨v,hv,rv⟩ := ((eventually_gt_atTop hi).and (right.eventually_gt_atTop H)).exists
  have leftBound : ∃ u : ℝ, u < lo ∧ ∀ t ∈ levels,
      if Even p.val.natDegree then t < p.val.eval u else p.val.eval u < t := by
    by_cases even : Even p.val.natDegree
    · rw [if_pos even] at left
      obtain ⟨u,hu,lu⟩ := ((eventually_lt_atBot lo).and (left.eventually_gt_atTop H)).exists
      exact ⟨u,hu,fun t ht => by simpa [even] using (lt_of_le_of_lt (hH ht) lu)⟩
    · rw [if_neg even] at left
      obtain ⟨u,hu,lu⟩ := ((eventually_lt_atBot lo).and (left.eventually_lt_atBot L)).exists
      exact ⟨u,hu,fun t ht => by simpa [even] using (lt_of_lt_of_le lu (hL ht))⟩
  obtain ⟨u,hu,left⟩ := leftBound
  have bounds (t : ℝ) (ht : t ∈ domain) : u < t ∧ t < v :=
    ⟨hu.trans_le (hlo ht),(hhi ht).trans_lt hv⟩
  have zero := bounds 0 (by simp [domain])
  refine ⟨u,v,zero.1.trans zero.2,fun x hx => bounds x (by simp [domain,hx]),?_,
    left,fun t ht => (hH ht).trans_lt rv⟩
  ext z
  simp only [openFiber,Finset.mem_filter,and_iff_left_iff_imp]
  intro hz
  exact bounds z (by simp [domain,hz])

end
end HiddenDegree.WalkRealization
