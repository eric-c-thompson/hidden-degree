import HiddenDegree.GridEncoding
import Mathlib.Tactic.Linarith

namespace HiddenDegree.GridCap

def size (d : Nat) : Nat := 2^(d^2)
def radius (d : Nat) := GridEncoding.height d (2^d)
def cap (d : Nat) := 1408*radius d+10
def envelope (d : Nat) : Nat := 2^((d+5)^2)

theorem grid_size (d : Nat) : (2^d:Nat)^d=size d := by rw [size,← pow_mul,pow_two]

theorem radius_formula (d : Nat) : radius d=(d*2^(2*d)+1)*2^(d*(d+1)) := by
  unfold radius GridEncoding.height
  rw [← pow_mul,show d*2=2*d by omega,show 2*2^d=(2:Nat)^(d+1) by rw [pow_succ,Nat.mul_comm],← pow_mul]
  rw [Nat.mul_comm (d+1) d]

theorem size_le_radius (d : Nat) : size d ≤ radius d := by
  rw [radius_formula,size]
  have a : (2:Nat)^(d^2) ≤ 2^(d*(d+1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact a.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem cap_le_envelope (d : Nat) : cap d ≤ envelope d := by
  have small := (show d < 2^d from Nat.lt_two_pow_self).le
  have k := Nat.mul_le_mul_right ((2:Nat)^(2*d)) small
  have prod : (2:Nat)^d*2^(2*d)=2^(3*d) := by rw [← pow_add]; congr 1; omega
  rw [prod] at k
  have bound : d*2^(2*d)+1 ≤ (2:Nat)^(3*d+1) := by rw [pow_succ]; have := Nat.two_pow_pos (3*d); omega
  have h := Nat.mul_le_mul_right ((2:Nat)^(d*(d+1))) bound
  rw [← pow_add] at h
  have inc : (3*d+1+d*(d+1))+11 ≤ (d+5)^2 := by nlinarith
  have hcap := Nat.pow_le_pow_right (n := 2) (by decide) inc
  have hpos := Nat.two_pow_pos (3*d+1+d*(d+1))
  rw [pow_add _ _ 11] at hcap
  norm_num at hcap
  unfold cap envelope; rw [radius_formula]; omega

/-- Bracket every sufficiently large integer cap between two consecutive
explicit majorants; this quantifies over all caps. -/
theorem bracket {M : Nat} (large : envelope 1 ≤ M) :
    ∃ d : Nat, 0 < d ∧ envelope d ≤ M ∧ M < envelope (d+1) := by
  have unbounded : ∃ j : Nat, M < envelope (j+1) := by
    refine ⟨M, (show M < 2^M from Nat.lt_two_pow_self).trans_le ?_⟩
    apply Nat.pow_le_pow_right (by decide); nlinarith
  let d := Nat.find unbounded
  have high : M < envelope (d+1) := Nat.find_spec unbounded
  have pos : 0 < d := by
    by_contra h
    rw [show d=0 by omega] at high
    exact (Nat.not_lt_of_ge large) high
  refine ⟨d,pos,?_,high⟩
  have low := Nat.find_min unbounded (show d-1 < d by omega)
  rw [show d-1+1=d by omega] at low
  omega

theorem ratio_bound {M d : Nat} (high : M < envelope (d+1)) (pos : 0 < d) :
    M^2 ≤ (size d)^2*2^(96*d) := by
  have b := Nat.pow_le_pow_left high.le 2
  unfold envelope at b
  unfold size
  rw [← pow_mul] at b
  rw [← pow_mul,← pow_add]
  exact b.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))

end HiddenDegree.GridCap
