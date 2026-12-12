import HiddenDegree.CriticalGapPolynomial
import HiddenDegree.SimplexRealization
import HiddenDegree.External.Brouwer

/-! Polynomial critical-value gaps of arbitrary prescribed positive proportions. -/
namespace HiddenDegree.GapRealization
open CriticalGapPolynomial SimplexRealization Polynomial Finset

noncomputable section

def gapTotal {n : Nat} (x : stdSimplex ℝ (Fin n)) : ℝ := ∑ i, valueGap x.val i

theorem gapTotal_pos {n : Nat} (x : stdSimplex ℝ (Fin n)) : 0 < gapTotal x := by
  by_contra! h
  have nn (i : Fin n) : 0 ≤ valueGap x.val i := abs_nonneg _
  have z : (∑ i, valueGap x.val i) = 0 := le_antisymm h (Finset.sum_nonneg (fun i _ => nn i))
  have each (i : Fin n) : x.val i = 0 :=
    (valueGap_eq_zero_iff x.property.1 i).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp z i (Finset.mem_univ _))
  have sum := x.property.2
  simp only [each,Finset.sum_const_zero] at sum
  exact zero_ne_one sum

def normalizedGaps {n : Nat} (x : stdSimplex ℝ (Fin n)) : stdSimplex ℝ (Fin n) :=
  ⟨fun i => valueGap x.val i / gapTotal x,
    fun i => div_nonneg (abs_nonneg _) (gapTotal_pos x).le,
    by simp only [div_eq_mul_inv,← Finset.sum_mul]; exact mul_inv_cancel₀ (gapTotal_pos x).ne'⟩

theorem continuous_normalizedGaps (n : Nat) :
    Continuous (normalizedGaps (n := n)) := by
  have gap (i : Fin n) : Continuous (fun x : stdSimplex ℝ (Fin n) => valueGap x.val i) :=
    (continuous_valueGap i).comp continuous_subtype_val
  have htotal : Continuous (gapTotal (n := n)) := continuous_finset_sum _ (fun i _ => gap i)
  exact (continuous_pi (fun i => (gap i).div htotal (fun x => (gapTotal_pos x).ne'))).subtype_mk _

/-- The absolute increments between successive critical values are any
specified positive list up to one common positive scale. The polynomial is
the primitive of the monic product over the partial sums of the gaps. -/
theorem prescribed_gap_ratios (n : ℕ+) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ g : Fin n → ℝ, (∀ i, 0 < g i) ∧ (∑ i, g i) = 1 ∧
      ∃ scale : ℝ, 0 < scale ∧ ∀ i, valueGap g i = scale * d i := by
  let D := ∑ i, d i
  have hD : 0 < D := Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty
  let t : stdSimplex ℝ (Fin n) := ⟨fun i => d i / D,
    fun i => div_nonneg (hd i).le hD.le,
    by simp only [div_eq_mul_inv,← Finset.sum_mul]; exact mul_inv_cancel₀ hD.ne'⟩
  have faces (x : stdSimplex ℝ (Fin n)) (i : Fin n) (h : x.val i = 0) :
      (normalizedGaps x).val i = 0 := by
    change valueGap x.val i / gapTotal x = 0
    rw [(valueGap_eq_zero_iff x.property.1 i).mpr h,zero_div]
  obtain ⟨x,hx,hit⟩ := hits_interior_of_fixed_point (fun f hf => _root_.Brouwer f hf)
    normalizedGaps (continuous_normalizedGaps n) faces t (fun i => div_pos (hd i) hD)
  refine ⟨x.val,hx,x.property.2,gapTotal x / D,div_pos (gapTotal_pos x) hD,?_⟩
  intro i
  have h := congrArg (fun y : stdSimplex ℝ (Fin n) => y.val i) hit
  change valueGap x.val i / gapTotal x = d i / D at h
  have h' := (div_eq_div_iff (gapTotal_pos x).ne' hD.ne').mp h
  field_simp [hD.ne']
  linarith only [h']

end
end HiddenDegree.GapRealization
