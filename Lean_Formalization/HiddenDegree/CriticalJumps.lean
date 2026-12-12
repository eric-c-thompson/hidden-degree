import HiddenDegree.PolynomialMidpoint
import HiddenDegree.Walk
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Each unit of height change at a critical value requires a distinct real
derivative root. Summing over different values gives the degree budget. -/
namespace HiddenDegree.CriticalLevels
open PolynomialFibers Polynomial
noncomputable section

def criticalPreimages (p : RealPolynomial) (c : ℝ) : Finset ℝ :=
  p.val.derivative.roots.toFinset.filter (fun x => p.val.eval x = c)

theorem mem_criticalPreimages {p : RealPolynomial} {c x : ℝ} :
    x ∈ criticalPreimages p c ↔ p.val.derivative.eval x = 0 ∧ p.val.eval x = c := by
  have nz : p.val.derivative ≠ 0 := fun h =>
    (Nat.ne_of_gt (natDegree_pos_iff_degree_pos.mpr p.property))
      (natDegree_eq_zero_of_derivative_eq_zero h)
  simp [criticalPreimages,Polynomial.mem_roots nz,Polynomial.IsRoot]

private def interiorMass (p : RealPolynomial) (c u v : ℝ) :=
  ((criticalPreimages p c).filter (fun x => u < x ∧ x < v)).card

private theorem mass_split (p : RealPolynomial) (c : ℝ) {u x v : ℝ}
    (hu : u < x) (hv : x < v) (hd : p.val.derivative.eval x = 0) :
    interiorMass p c u v = interiorMass p c u x +
      (if p.val.eval x = c then 1 else 0) + interiorMass p c x v := by
  simpa only [interiorMass,mem_criticalPreimages,hd,true_and] using
    card_between_split (criticalPreimages p c) hu hv

private def branch (a b y : ℝ) : Nat :=
  if (a<y ∧ y<b) ∨ (b<y ∧ y<a) then 1 else 0

private def changeWithin (m n k : Nat) : Prop := m ≤ n+k ∧ n ≤ m+k

private theorem branch_change {l c r a b : ℝ} (hl : l < c) (hr : c < r)
    (ha : OutsideOrCenter l c r a) (hb : OutsideOrCenter l c r b) :
    changeWithin (branch a b l) (branch a b r)
      ((if a=c then 1 else 0) + (if b=c then 1 else 0)) := by
  rcases ha with h | h | h <;> rcases hb with k | k | k <;>
    unfold branch changeWithin <;> split_ifs <;> first | decide | omega | grind

private def openChange (p : RealPolynomial) (l c r u v : ℝ) :=
  changeWithin (openFiber p u v l).card (openFiber p u v r).card
    (2*interiorMass p c u v + (if p.val.eval u=c then 1 else 0) +
      (if p.val.eval v=c then 1 else 0))

private theorem open_change (p : RealPolynomial) {l c r : ℝ} (hl : l < c) (hr : c < r)
    (hc : ∀ x, p.val.derivative.eval x = 0 → OutsideOrCenter l c r (p.val.eval x))
    {u v : ℝ} (hv : u < v) :
    OutsideOrCenter l c r (p.val.eval u) → OutsideOrCenter l c r (p.val.eval v) →
    openChange p l c r u v := by
  refine induction_on_branches p (P := fun u v => OutsideOrCenter l c r (p.val.eval u) →
    OutsideOrCenter l c r (p.val.eval v) → openChange p l c r u v) ?_ ?_ hv
  · intro u v hv mono huval hvval
    have H := branch_change hl hr huval hvval
    unfold openChange changeWithin
    simp only [count_on_branch p hv mono]
    unfold changeWithin branch at H
    constructor <;> omega
  · intro u x v hux hxv hd left right huval hvval
    have sx := hc x hd
    have L := left huval sx
    have R := right sx hvval
    have mass := mass_split p c hux hxv hd
    have el : p.val.eval x ≠ l := by rcases sx with h | h | h <;> linarith
    have er : p.val.eval x ≠ r := by rcases sx with h | h | h <;> linarith
    unfold openChange changeWithin at L R ⊢
    simp only [openFiber_split p hux hxv,if_neg el,if_neg er]
    constructor <;> omega

theorem polynomial_jump_bound (p : RealPolynomial) {l c r : ℝ} (hl : l < c) (hr : c < r)
    (hc : ∀ x, p.val.derivative.eval x = 0 → OutsideOrCenter l c r (p.val.eval x)) :
    Walk.distance (fiberCount p l) (fiberCount p r) ≤ 2*(criticalPreimages p c).card := by
  obtain ⟨B,hB,ends,ends',small⟩ := enclosing_interval p l c r
  have classify {z : ℝ} (hz : z<l ∨ r<z) : OutsideOrCenter l c r z :=
    hz.elim Or.inl (fun h => Or.inr (Or.inr h))
  have ne {z : ℝ} (hz : z<l ∨ r<z) : z ≠ c := by rcases hz with h | h <;> linarith
  have h := open_change p hl hr hc (show -B<B by linarith) (classify ends) (classify ends')
  simp only [openChange,changeWithin,small l (Or.inl rfl),small r (Or.inr (Or.inr rfl)),
    if_neg (ne ends),if_neg (ne ends'),Nat.add_zero] at h
  have mass : interiorMass p c (-B) B ≤ (criticalPreimages p c).card :=
    Finset.card_filter_le _ _
  unfold Walk.distance fiberCount
  omega

theorem total_critical_mass_le (p : RealPolynomial) (levels : Finset ℝ) :
    (∑ c ∈ levels, (criticalPreimages p c).card) ≤ p.val.natDegree - 1 := by
  classical
  unfold criticalPreimages
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
    (p.val.derivative.card_roots'.trans p.val.natDegree_derivative_le))

/-- Degree charge for any family of regular probes isolating the indicated
distinct central levels. The factors of two convert counts to walk heights. -/
theorem sum_height_changes_le_degree (p : RealPolynomial) (levels : Finset ℝ)
    (l r : ℝ → ℝ) (before after : ℝ → Nat) (ε : Nat)
    (bands : ∀ c ∈ levels, l c < c ∧ c < r c ∧
      ∀ x, p.val.derivative.eval x = 0 → OutsideOrCenter (l c) c (r c) (p.val.eval x))
    (counts : ∀ c ∈ levels, fiberCount p (l c) = ε+2*before c ∧
      fiberCount p (r c) = ε+2*after c) :
    1 + (∑ c ∈ levels, Walk.distance (before c) (after c)) ≤ p.val.natDegree := by
  have h : (∑ c ∈ levels, Walk.distance (before c) (after c)) ≤
      ∑ c ∈ levels, (criticalPreimages p c).card := by
    apply Finset.sum_le_sum
    intro c hc
    obtain ⟨hl,hr,hiso⟩ := bands c hc
    have jump := polynomial_jump_bound p hl hr hiso
    rw [(counts c hc).1,(counts c hc).2] at jump
    unfold Walk.distance at jump ⊢
    omega
  have := total_critical_mass_le p levels
  have := natDegree_pos_iff_degree_pos.mpr p.property
  omega

end
end HiddenDegree.CriticalLevels
