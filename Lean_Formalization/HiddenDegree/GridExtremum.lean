import HiddenDegree.GridCap
import HiddenDegree.GridSaturation
import HiddenDegree.EntryRates

namespace HiddenDegree.GridExtremum
open Walk LadderHeights LadderDistance EvenShadow PositiveDefect GridCap Filter
noncomputable section

/-- A dimension-d grid with side length 2^d, at its actual published cap. -/
theorem at_cap (d : Nat) (hd : 0 < d) : (size d)^2 ≤ maximum (GridCap.cap d) := by
  let n := size d-1
  have hm : 2 ≤ (2:Nat)^d := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hd
  have two : 2 ≤ size d := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (show 1 ≤ d^2 by nlinarith)
  have hn : 0 < n := by dsimp [n]; omega
  let C : Centers n (GridCap.radius d) := by simpa only [grid_size] using grid d (2^d) hm
  let real := realizable C
  let reach := center_reached C (Nat.le_refl n)
  have hp : 0 < C.v n := (show 0 < 64 by decide).trans_le (positive_center C (Nat.le_refl _) hn)
  have member : (defect real reach).toNat∈values (GridCap.cap d) :=
    Or.inr ⟨_,real,_,hp,reach,fun a ha => LadderTravel.cap C ha,rfl⟩
  have bound : (defect real reach).toNat ≤ maximum (GridCap.cap d) := le_csSup ⟨_,fun _ h => pointwise h⟩ member
  have estimate := (defect_bounds C hn).1
  change (C.v n:ℤ)+(GridBands.length C.v n:ℤ)-48*(n:ℤ)-8 ≤ defect real reach at estimate
  have travel : 576*(GridCap.radius d:ℤ)*(n:ℤ) ≤ (GridBands.length C.v n:ℤ) := by exact_mod_cast GridSaturation.band_length C
  have scale : (size d:ℤ) ≤ (GridCap.radius d:ℤ) := by exact_mod_cast size_le_radius d
  have eqN : size d=n+1 := by dsimp [n]; omega
  have eqI : (size d:ℤ)=(n:ℤ)+1 := by exact_mod_cast eqN
  have nr : (1:ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have low : ((size d:ℤ)^2) ≤ defect real reach := by
    rw [eqI] at scale ⊢
    nlinarith [mul_le_mul_of_nonneg_right scale (Int.natCast_nonneg n), sq_nonneg (n:ℤ), Int.natCast_nonneg (C.v n)]
  apply le_trans _ bound
  have castLow : (↑((size d)^2):ℤ) ≤ defect real reach := by simpa using low
  omega

theorem lower : ∀ᶠ M : Nat in atTop, (M:ℝ)^2*Real.exp (-(96:ℝ)*Real.sqrt (Real.log M)) ≤ (maximum M:ℝ) := by
  filter_upwards [eventually_ge_atTop (envelope 1)] with M large
  obtain ⟨d,hd,lo,hi⟩ := bracket large
  have seed := (at_cap d hd).trans (monotone ((cap_le_envelope d).trans lo))
  have ratio := (ratio_bound hi hd).trans (Nat.mul_le_mul_right _ seed)
  have realRatio : (M:ℝ)^2 ≤ (maximum M:ℝ)*(2:ℝ)^(96*d) := by exact_mod_cast ratio
  have small : (2:Nat)^(d^2) ≤ M :=
    (Nat.pow_le_pow_right (by decide) (show d^2 ≤ (d+5)^2 by nlinarith)).trans lo
  have logBound := Real.log_le_log (by positivity : (0:ℝ)<2^(d^2))
    (show (2:ℝ)^(d^2) ≤ (M:ℝ) by exact_mod_cast small)
  rw [Real.log_pow] at logBound
  push_cast at logBound
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logOne : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have coeff : (d:ℝ)*Real.log 2 ≤ Real.sqrt (Real.log M) := by
    apply Real.le_sqrt_of_sq_le
    calc ((d:ℝ)*Real.log 2)^2 = ((d:ℝ)^2*Real.log 2)*Real.log 2 := by ring
         _ ≤ ((d:ℝ)^2*Real.log 2)*1 := mul_le_mul_of_nonneg_left logOne (by positivity)
         _ ≤ _ := by simpa using logBound
  have exponential : (2:ℝ)^(96*d) ≤ Real.exp (96*Real.sqrt (Real.log M)) := by
    rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^(96*d)),Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast; nlinarith
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact realRatio.trans (mul_le_mul_of_nonneg_left exponential (Nat.cast_nonneg _))

/-- The logarithmic exponent needs only the grid lower estimate and the
qualitative subquadratic upper bound. -/
theorem logarithmic : Tendsto (fun M : Nat => Real.log (maximum M)/Real.log M) atTop (nhds 2) := by
  have growth : Tendsto (fun M : Nat => Real.sqrt (Real.log M)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have upper := (Metric.tendsto_nhds.mp subquadratic) 1 (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [lower,upper,eventually_ge_atTop 2,growth.eventually_ge_atTop (96/ε+1)] with M low up m far
  have mr : (1:ℝ)<M := by exact_mod_cast (show 1 < M by omega)
  have mp := (zero_lt_one.trans mr)
  have lp := Real.log_pos mr
  have rp := Real.sqrt_pos.mpr lp
  have positive : (0:ℝ)<maximum M := (mul_pos (sq_pos_of_pos mp) (Real.exp_pos _)).trans_le low
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at up
  have lu := Real.log_le_log positive ((div_le_one (sq_pos_of_pos mp)).mp up.le)
  have ll := Real.log_le_log (mul_pos (sq_pos_of_pos mp) (Real.exp_pos _)) low
  rw [Real.log_pow] at lu
  rw [Real.log_mul (sq_pos_of_pos mp).ne' (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at ll
  have ratio : Real.log (maximum M)/Real.log M ≤ 2 := (div_le_iff₀ lp).mpr (by simpa using lu)
  have gap : (96:ℝ) < ε*Real.sqrt (Real.log M) := by
    have := (div_lt_iff₀ he).mp (show 96/ε < Real.sqrt (Real.log M) by linarith)
    linarith
  have small := mul_lt_mul_of_pos_right gap rp
  rw [mul_assoc,Real.mul_self_sqrt lp.le] at small
  have below : 2-ε < Real.log (maximum M)/Real.log M := (lt_div_iff₀ lp).mpr (by norm_num at ll; nlinarith)
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ratio)]; linarith

/-- The entire numbered assertion. Only the quantitative estimate for r₃
is supplied by the caller. All grid and qualitative conclusions are unconditional. -/
theorem theorem_six_two {c : ℝ} (pos : 0<c) (externalRate : EntryRates.RothEstimate EntryRates.bloomRate c) :
    (∃ c' > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ M : Nat in atTop,
      (M:ℝ)^2*Real.exp (-C*Real.sqrt (Real.log M)) ≤ (maximum M:ℝ) ∧
      (maximum M:ℝ) ≤ (M:ℝ)^2*Real.exp (-c'*EntryRates.bloomRate M)) ∧
    Tendsto (fun M : Nat => Real.log (maximum M)/Real.log M) atTop (nhds 2) ∧
    Tendsto (fun M : Nat => (maximum M:ℝ)/(M:ℝ)^2) atTop (nhds 0) ∧
    Tendsto (fun t : Nat => (GridSaturation.delta t:ℝ)/((GridSaturation.u t:ℝ)+(GridSaturation.dist t:ℝ))) atTop (nhds 1) ∧
    Tendsto (fun t : Nat => (GridSaturation.dist t:ℝ)/(GridSaturation.cap t:ℝ)) atTop atTop := by
  obtain ⟨c',hc',upper⟩ := EntryRates.bloom_sisask c pos externalRate
  exact ⟨⟨c',hc',96,by norm_num,lower.and upper⟩,logarithmic,subquadratic,GridSaturation.saturation,GridSaturation.distance_growth⟩

end
end HiddenDegree.GridExtremum
