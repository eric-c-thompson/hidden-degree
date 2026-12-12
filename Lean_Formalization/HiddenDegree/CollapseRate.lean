import HiddenDegree.DilationCoefficient

namespace HiddenDegree.PolynomialConsequences
open PolynomialFibers Filter
noncomputable section

def comparisonRatio (q : Nat) : ℝ := (64*q+3 : ℝ)/(16*(q:ℝ)^2+11)

theorem even_ratio_le {q : Nat} (hq : 2≤q) (even : Even q) :
    (minimumDegree _ (inserted_real hq) : ℝ) / minimumDegree _ (original_real (by omega : 0<q))
      ≤ comparisonRatio q := by
  have e : q%2≠1 := by obtain ⟨i,hi⟩ := even; omega
  rw [original_degree (by omega : 0<q),if_neg e,Nat.add_zero]
  unfold comparisonRatio
  have up : (minimumDegree _ (inserted_real hq) : ℝ)≤64*q+3 := by
    exact_mod_cast (inserted_degree_bounds hq).2
  push_cast
  rw [pow_two,←mul_assoc]
  exact div_le_div_of_nonneg_right up (by positivity)

/-- The comparison function itself is asymptotic to 4/q. This is
stronger than merely proving that both expressions tend to zero. -/
theorem comparison_asymptotic :
    Tendsto (fun q : Nat => comparisonRatio q / (4/(q:ℝ))) atTop (nhds 1) := by
  have inv : Tendsto (fun q : Nat => (q:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have num := (tendsto_const_nhds (x := (64:ℝ))).add (inv.const_mul 3)
  have den := ((tendsto_const_nhds (x := (16:ℝ))).add ((inv.pow 2).const_mul 11)).const_mul 4
  have ratio := num.div den (by norm_num)
  have val : (64+3*0:ℝ)/(4*(16+11*0^2))=1 := by norm_num
  rw [val] at ratio
  apply ratio.congr'
  filter_upwards [eventually_ge_atTop 1] with q hq
  have p : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  change (64+3*(q:ℝ)⁻¹)/(4*(16+11*((q:ℝ)⁻¹)^2))=_
  unfold comparisonRatio
  field_simp

end
end HiddenDegree.PolynomialConsequences
