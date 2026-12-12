import HiddenDegree.InterlacedEstimates
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace HiddenDegree.InterlacedSums
open Filter Asymptotics
noncomputable section

private theorem invB : Tendsto (fun n : Nat => (B n:ℝ)⁻¹) atTop (nhds 0) := by
  apply tendsto_inv_atTop_zero.comp
  simpa [B] using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3))

private theorem invQ : Tendsto (fun n : Nat => (Q n:ℝ)⁻¹) atTop (nhds 0) := by
  apply tendsto_inv_atTop_zero.comp
  have grow : Tendsto (fun n : Nat => 3*n+3) atTop atTop :=
    tendsto_atTop.2 (fun b => (eventually_ge_atTop b).mono fun _ h => by omega)
  simpa [Q] using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).comp grow

private theorem inverse : Tendsto (fun n : Nat => (n:ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem endpoint_limit : Tendsto (fun n : Nat => (u n:ℝ)/Q n) atTop (nhds 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add invB)
  · exact (eventually_ge_atTop 2).mono fun _ hn => (relative_bounds hn).1
  · exact (eventually_ge_atTop 2).mono fun _ hn => (relative_bounds hn).2.1

theorem length_limit : Tendsto (fun n : Nat => (L n:ℝ)/((last n:ℝ)*Q n)) atTop (nhds 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub invB)
    (by simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add invB)
  · exact (eventually_ge_atTop 2).mono fun _ hn => (relative_bounds hn).2.2.1
  · exact (eventually_ge_atTop 2).mono fun _ hn => (relative_bounds hn).2.2.2

private theorem capOverQ : Tendsto (fun n : Nat => (M n:ℝ)/Q n) atTop (nhds 2) := by
  have t := invQ.add (endpoint_limit.const_mul 2)
  norm_num at t
  apply t.congr'
  filter_upwards with n
  have q : (Q n:ℝ)≠0 := by dsimp [Q]; positivity
  unfold M; push_cast; field_simp

theorem cap_limit : Tendsto (fun n : Nat => (M n:ℝ)/(2*Q n)) atTop (nhds 1) := by
  have h := capOverQ.div_const 2
  norm_num at h
  exact h.congr (fun n => by ring)

private theorem log_cap : Tendsto (fun n : Nat => Real.log (M n)/n) atTop (nhds (3*Real.log 3)) := by
  have lg := (Real.continuousAt_log (by norm_num : (2:ℝ)≠0)).tendsto.comp capOverQ
  have small := lg.mul inverse
  have q := ((tendsto_const_nhds (x := (3:ℝ))).add (inverse.const_mul 3)).mul_const (Real.log 3)
  have total := small.add q
  simp only [mul_zero,zero_add,add_zero] at total
  apply total.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pn : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  have pq : (Q n:ℝ)≠0 := by dsimp [Q]; positivity
  have pm : (M n:ℝ)≠0 := by dsimp [M]; positivity
  have qlog : Real.log (Q n)=(3*(n:ℝ)+3)*Real.log 3 := by simp [Q,Real.log_pow]
  change Real.log ((M n:ℝ)/Q n)*(n:ℝ)⁻¹+(3+3*(n:ℝ)⁻¹)*Real.log 3=_
  rw [Real.log_div pm pq,qlog]
  field_simp; ring

private theorem last_scale : Tendsto (fun n : Nat => (last n:ℝ)/n) atTop (nhds 2) := by
  have t := (tendsto_const_nhds (x := (2:ℝ))).sub inverse
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nz : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  dsimp [last]
  rw [Nat.cast_sub (by omega)]; push_cast; field_simp

/-- Leading constant for the magnitude of the signed entry defect, with the
manuscript's cap taken at the maximum odd fiber cardinality. -/
theorem normalized_loss : Tendsto (fun n : Nat => ((L n:ℝ)-u n)/((M n:ℝ)*Real.log (M n)))
    atTop (nhds (1/(3*Real.log 3))) := by
  have num := (length_limit.mul last_scale).sub (endpoint_limit.mul inverse)
  have den := capOverQ.mul log_cap
  have logpos : 0<Real.log 3 := Real.log_pos (by norm_num)
  have t := num.div den (by positivity)
  have val : ((1:ℝ)*2-1*0)/(2*(3*Real.log 3))=1/(3*Real.log 3) := by ring
  rw [val] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have nz : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  have pq : (Q n:ℝ)≠0 := by dsimp [Q]; positivity
  have pl : (last n:ℝ)≠0 := by exact_mod_cast (show last n≠0 by unfold last; omega)
  have pm : (M n:ℝ)≠0 := by dsimp [M]; positivity
  change ((L n/((last n:ℝ)*Q n))*((last n:ℝ)/n) - (u n/(Q n:ℝ))*(n:ℝ)⁻¹)/
      (((M n:ℝ)/Q n)*(Real.log (M n)/n))=_
  by_cases lz : Real.log (M n)=0
  · simp [lz]
  · field_simp

end
end HiddenDegree.InterlacedSums
