import HiddenDegree.CriticalLevels
import HiddenDegree.PolynomialOrientation
import Mathlib.Analysis.Polynomial.Basic

namespace HiddenDegree.CriticalLevels
open PolynomialFibers Polynomial Filter Set
noncomputable section

/-- All derivative roots lie in the interior of a symmetric bounded interval. -/
theorem bounded_critical_points (p : RealPolynomial) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, p.val.derivative.eval x = 0 → |x| < B := by
  classical
  obtain ⟨T,hT⟩ := ((p.val.derivative.roots.toFinset.image abs).finite_toSet).bddAbove
  refine ⟨max T 0 + 1, by linarith [le_max_right T 0], ?_⟩
  intro x hx
  have nz : p.val.derivative ≠ 0 := fun h =>
    (Nat.ne_of_gt (natDegree_pos_iff_degree_pos.mpr p.property))
      (natDegree_eq_zero_of_derivative_eq_zero h)
  have mem : x ∈ p.val.derivative.roots.toFinset := by
    simpa [Polynomial.mem_roots nz,Polynomial.IsRoot] using hx
  have h : |x| ≤ T := hT (Finset.mem_image.mpr ⟨x,mem,rfl⟩)
  linarith [le_max_left T 0]

private def endFilter (up : Bool) : Filter ℝ := if up then atTop else atBot
private def beyond (up : Bool) (y v : ℝ) : Prop := if up then y < v else v < y

private theorem eventually_beyond {p : RealPolynomial} {f : Filter ℝ} {up : Bool}
    (h : Tendsto p.val.eval f (endFilter up)) (y : ℝ) :
    ∀ᶠ x in f, beyond up y (p.val.eval x) := by
  cases up
  · exact h.eventually_lt_atBot y
  · exact h.eventually_gt_atTop y

/-- For sufficiently large ordinates, each tail pointing upward supplies exactly one root. -/
theorem upper_tail_count (p : RealPolynomial) (leftUp rightUp : Bool)
    (hl : Tendsto p.val.eval atBot (if leftUp then atTop else atBot))
    (hr : Tendsto p.val.eval atTop (if rightUp then atTop else atBot)) :
    ∀ᶠ y in atTop, fiberCount p y =
      (if leftUp then 1 else 0) + (if rightUp then 1 else 0) := by
  classical
  obtain ⟨B,hB,cut⟩ := bounded_critical_points p
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image p.val.continuousOn
  filter_upwards [eventually_gt_atTop K] with y hy
  have core (x : ℝ) (hx : x ∈ Icc (-B) B) : p.val.eval x < y :=
    lt_of_le_of_lt (hK ⟨x,hx,rfl⟩) hy
  have B' : -B < B := by linarith
  have lo := core (-B) ⟨le_rfl,B'.le⟩
  have hi := core B ⟨B'.le,le_rfl⟩
  obtain ⟨U,hU⟩ := (((fiber p y).image abs).finite_toSet).bddAbove
  obtain ⟨a,ha,aval⟩ := ((eventually_lt_atBot (min (-U) (-B))).and
    (eventually_beyond (p := p) (up := leftUp) hl y)).exists
  obtain ⟨b,hb,bval⟩ := ((eventually_gt_atTop (max U B)).and
    (eventually_beyond (p := p) (up := rightUp) hr y)).exists
  have haB : a < -B := lt_of_lt_of_le ha (min_le_right _ _)
  have hbB : B < b := lt_of_le_of_lt (le_max_right _ _) hb
  have whole : openFiber p a b y = fiber p y := by
    ext x
    constructor
    · exact fun hx => (Finset.mem_filter.mp hx).1
    · intro hx
      have h : |x| ≤ U := hU (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
      obtain ⟨hx₁,hx₂⟩ := abs_le.mp h
      exact Finset.mem_filter.mpr ⟨hx,
        lt_of_lt_of_le (lt_of_lt_of_le ha (min_le_left _ _)) hx₁,
        lt_of_le_of_lt hx₂ (lt_of_le_of_lt (le_max_left _ _) hb)⟩
  have empty : openFiber p (-B) B y = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨eq,h₁,h₂⟩ := mem_openFiber.mp hx
    exact (core x ⟨h₁.le,h₂.le⟩).ne eq
  have left := monotone_branch p a (-B) (by
    intro x hx hz
    exact (not_lt_of_ge (abs_lt.mp (cut x hz)).1.le) hx.2)
  have right := monotone_branch p B b (by
    intro x hx hz
    exact (not_lt_of_ge (abs_lt.mp (cut x hz)).2.le) hx.1)
  rw [fiberCount, ← whole,openFiber_split p haB (B'.trans hbB),openFiber_split p B' hbB,
    empty,Finset.card_empty, if_neg lo.ne, if_neg hi.ne,count_on_branch p haB left,
    count_on_branch p hbB right]
  cases leftUp <;> cases rightUp <;> simp only [beyond,Bool.false_eq_true,if_false,if_true] at * <;>
    split_ifs <;> first | rfl | omega | grind


private theorem neg_limit {p : RealPolynomial} {f : Filter ℝ} {up : Bool}
    (h : Tendsto p.val.eval f (endFilter up)) :
    Tendsto (negateOutput p).val.eval f (endFilter (!up)) := by
  cases up
  · simpa [Function.comp_def,negateOutput,endFilter] using
      (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop).comp h
  · simpa [Function.comp_def,negateOutput,endFilter] using
      (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot).comp h

theorem lower_tail_count (p : RealPolynomial) (leftUp rightUp : Bool)
    (hl : Tendsto p.val.eval atBot (if leftUp then atTop else atBot))
    (hr : Tendsto p.val.eval atTop (if rightUp then atTop else atBot)) :
    ∀ᶠ y in atBot, fiberCount p y =
      (if !leftUp then 1 else 0) + (if !rightUp then 1 else 0) := by
  have high := upper_tail_count (negateOutput p) (!leftUp) (!rightUp)
    (neg_limit (p := p) (up := leftUp) hl) (neg_limit (p := p) (up := rightUp) hr)
  have neg := (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop).eventually high
  filter_upwards [neg] with y hy
  simpa only [fiberCount,fiber_negateOutput,neg_neg] using hy

theorem positive_leading_tail_counts (p : RealPolynomial) (hs : 0 ≤ p.val.leadingCoeff) :
    (∀ᶠ y in atTop, fiberCount p y = if Even p.val.natDegree then 2 else 1) ∧
    (∀ᶠ y in atBot, fiberCount p y = if Even p.val.natDegree then 0 else 1) := by
  obtain ⟨hr,hl⟩ := tails_of_nonnegative_leadingCoeff p hs
  by_cases he : Even p.val.natDegree
  · rw [if_pos he] at hl
    simpa [he] using And.intro (upper_tail_count p true true hl hr) (lower_tail_count p true true hl hr)
  · rw [if_neg he] at hl
    simpa [he] using And.intro (upper_tail_count p false true hl hr) (lower_tail_count p false true hl hr)

/-- The tail normalization used to start the sweep preserves both the actual
spectrum and the degree. This statement covers either sign of leading coefficient. -/
theorem normalized_tail_counts (p : RealPolynomial) :
    ∃ g : RealPolynomial, (g = p ∨ g = negateOutput p) ∧ spectrum g = spectrum p ∧
      g.val.natDegree = p.val.natDegree ∧ 0 ≤ g.val.leadingCoeff ∧
      (∀ᶠ y in atTop, fiberCount g y = if Even p.val.natDegree then 2 else 1) ∧
      (∀ᶠ y in atBot, fiberCount g y = if Even p.val.natDegree then 0 else 1) := by
  rcases le_total 0 p.val.leadingCoeff with hs | hs
  · exact ⟨p,Or.inl rfl,rfl,rfl,hs,positive_leading_tail_counts p hs⟩
  · have deg : (negateOutput p).val.natDegree = p.val.natDegree := by simp [negateOutput]
    have coeff : 0 ≤ (negateOutput p).val.leadingCoeff := by simpa [negateOutput] using hs
    exact ⟨negateOutput p,Or.inr rfl,spectrum_negateOutput p,deg,coeff,
      by simpa only [deg] using positive_leading_tail_counts (negateOutput p) coeff⟩


end
end HiddenDegree.CriticalLevels
