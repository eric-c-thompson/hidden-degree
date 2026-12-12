import HiddenDegree.GridExtremum

namespace HiddenDegree.GridSizeEstimates
open GridCap Filter Asymptotics

theorem bounds (d : Nat) : size d ≤ GridCap.cap d ∧ GridCap.cap d ≤ envelope d := by
  refine ⟨(size_le_radius d).trans ?_,cap_le_envelope d⟩
  unfold GridCap.cap; omega

private theorem split (d k : Nat) : (2:Nat)^((d+k)^2)=size d*2^(2*k*d+k^2) := by
  rw [size,← pow_add]; congr 1; ring

theorem count {d : Nat} (hd : 0 < d) : GridCap.cap d ≤ (size d-1)*2^(36*d) := by
  have pair := (bounds d).2
  unfold envelope at pair
  rw [split] at pair
  have big : 2 ≤ size d := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (show 1 ≤ d^2 by nlinarith)
  have gap : size d ≤ (size d-1)*2 := by omega
  have expo : 2*5*d+5^2+1 ≤ 36*d := by omega
  calc GridCap.cap d ≤ _ := pair
       _ ≤ ((size d-1)*2)*2^(2*5*d+5^2) := Nat.mul_le_mul_right _ gap
       _ = (size d-1)*2^(2*5*d+5^2+1) := by rw [pow_succ]; ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) expo)

theorem successor {d : Nat} (hd : 0 < d) : GridCap.cap (d+1) ≤ GridCap.cap d*2^(48*d) := by
  have bound := (bounds (d+1)).2
  change GridCap.cap (d+1) ≤ 2^((d+6)^2) at bound
  rw [split] at bound
  exact bound.trans (Nat.mul_le_mul (bounds d).1 (Nat.pow_le_pow_right (by decide) (by omega)))

theorem log_bounds {d : Nat} (hd : 0 < d) :
    0 ≤ Real.log (GridCap.cap d)-(d:ℝ)^2*Real.log 2 ∧
    Real.log (GridCap.cap d)-(d:ℝ)^2*Real.log 2 ≤ 35*(d:ℝ) := by
  have b := bounds d
  have pos : (0:ℝ)<GridCap.cap d := by unfold GridCap.cap; positivity
  have l := Real.log_le_log (by positivity : (0:ℝ)<2^(d^2))
    (show (2:ℝ)^(d^2) ≤ (GridCap.cap d:ℝ) by exact_mod_cast b.1)
  have h := Real.log_le_log pos
    (show (GridCap.cap d:ℝ) ≤ (2:ℝ)^((d+5)^2) by exact_mod_cast b.2)
  rw [Real.log_pow] at l h
  push_cast at l h
  have logOne : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have dr : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left logOne (show (0:ℝ) ≤ 10*d+25 by positivity)]

theorem log_error : (fun d : Nat => Real.log (GridCap.cap d)-(d:ℝ)^2*Real.log 2) =O[atTop]
    (fun d : Nat => (d:ℝ)+Real.log ((d:ℝ)+1)) := by
  apply isBigO_iff.mpr
  refine ⟨35,?_⟩
  filter_upwards [eventually_ge_atTop 1] with d hd
  have ⟨l,h⟩ := log_bounds hd
  have dn : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have add := Real.log_nonneg (show (1:ℝ) ≤ (d:ℝ)+1 by linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg l,abs_of_nonneg (add_nonneg (Nat.cast_nonneg d) add)]
  linarith

private theorem power_le_exp (a d : Nat) : (2:ℝ)^(a*d) ≤ Real.exp ((a:ℝ)*d) := by
  have logOne : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^(a*d)),Real.log_pow]
  apply Real.exp_le_exp.mpr
  push_cast; nlinarith [mul_le_mul_of_nonneg_left logOne (show (0:ℝ) ≤ (a:ℝ)*d by positivity)]

theorem actual_cap_estimates {d : Nat} (hd : 0 < d) :
    (GridCap.cap d:ℝ)*Real.exp (-36*(d:ℝ)) ≤ ((size d-1:Nat):ℝ) ∧
    (GridCap.cap (d+1):ℝ)/(GridCap.cap d:ℝ) ≤ Real.exp (48*(d:ℝ)) := by
  obtain h := count hd
  have one : (GridCap.cap d:ℝ) ≤ ((size d-1:Nat):ℝ)*(2:ℝ)^(36*d) := by exact_mod_cast h
  have two : (GridCap.cap (d+1):ℝ) ≤ (GridCap.cap d:ℝ)*(2:ℝ)^(48*d) := by exact_mod_cast successor hd
  constructor
  · rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    exact one.trans (mul_le_mul_of_nonneg_left (power_le_exp 36 d) (Nat.cast_nonneg _))
  · apply (div_le_iff₀ (show (0:ℝ)<GridCap.cap d by unfold GridCap.cap; positivity)).mpr
    rw [mul_comm (Real.exp _)]
    exact two.trans (mul_le_mul_of_nonneg_left (power_le_exp 48 d) (Nat.cast_nonneg _))

end HiddenDegree.GridSizeEstimates
