import HiddenDegree.PolynomialParity

/-! Output reflection preserves the spectrum. With upward even tails, every
ordinate above the global minimum has preimages on both sides of a minimizer. -/

namespace HiddenDegree.PolynomialFibers
open Polynomial Filter Set
noncomputable section

def negateOutput (p : RealPolynomial) : RealPolynomial := ⟨-p.val, by simpa using p.property⟩

theorem fiber_negateOutput (p : RealPolynomial) (y : ℝ) :
    fiber (negateOutput p) y = fiber p (-y) := by
  ext x
  simp only [mem_fiber, negateOutput, eval_neg, neg_eq_iff_eq_neg]

theorem spectrum_negateOutput (p : RealPolynomial) : spectrum (negateOutput p) = spectrum p := by
  ext n
  simp only [mem_spectrum, fiberCount, fiber_negateOutput]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨-y,hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨-y,by simpa using hy⟩

theorem zero_absent_iff_odd_degree (p : RealPolynomial) :
    0 ∉ spectrum p ↔ Odd p.val.natDegree := by
  rw [zero_mem_spectrum_iff_even_degree, Nat.not_even_iff_odd]

/-- If both tails tend upward and some input lies below a given ordinate,
there is a preimage on either side of that input. -/
theorem two_preimages_of_upward_tails (p : RealPolynomial) {y z : ℝ}
    (left : Tendsto p.val.eval atBot atTop) (right : Tendsto p.val.eval atTop atTop)
    (hz : p.val.eval z < y) : 2 ≤ fiberCount p y := by
  obtain ⟨a,ha,ha'⟩ := ((eventually_lt_atBot z).and (left.eventually_gt_atTop y)).exists
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop z).and (right.eventually_gt_atTop y)).exists
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' ha.le p.val.continuousOn
    (show y ∈ Ioo (p.val.eval z) (p.val.eval a) from ⟨hz,ha'⟩)
  obtain ⟨w,hw,ew⟩ := intermediate_value_Ioo hb.le p.val.continuousOn
    (show y ∈ Ioo (p.val.eval z) (p.val.eval b) from ⟨hz,hb'⟩)
  exact Finset.one_lt_card.mpr ⟨x,(mem_fiber ..).mpr ex,w,(mem_fiber ..).mpr ew,
    (lt_trans hx.2 hw.1).ne⟩

theorem even_upward_fiber_lower (p : RealPolynomial) (he : Even p.val.natDegree)
    (hs : 0 ≤ p.val.leadingCoeff) :
    ∃ m : ℝ, (∃ z, p.val.eval z = m) ∧ (∀ x, m ≤ p.val.eval x) ∧
      ∀ y : ℝ, m < y → 2 ≤ fiberCount p y := by
  obtain ⟨right,hl⟩ := tails_of_nonnegative_leadingCoeff p hs
  have left : Tendsto p.val.eval atBot atTop := by simpa only [if_pos he] using hl
  have both : Tendsto p.val.eval (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact left.sup right
  obtain ⟨z,hz⟩ := p.val.continuous.exists_forall_le both
  exact ⟨_,⟨z,rfl⟩,hz,fun _ hy => two_preimages_of_upward_tails p left right hy⟩

end
end HiddenDegree.PolynomialFibers
