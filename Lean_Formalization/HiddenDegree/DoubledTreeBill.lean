import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Asymptotics.Defs

/-! Exact evaluation on multiples of six, and a uniform error bound for the
elementary doubled-tree travel estimate in the comparison in Appendix A. -/
namespace HiddenDegree.DoubledTreeBill
open Filter Asymptotics

def charge (r a : ℕ) : ℕ := max (max a (r - a)) (2 * min a (r - a))

def vertexSum (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, charge r (i + 1)

def travelBound (r : ℕ) : ℕ := 2 * vertexSum r + 2 * ((r*r+1)/2)

theorem vertexSum_mono : Monotone vertexSum := by
  intro a b hab
  unfold vertexSum
  calc
    _ ≤ ∑ i ∈ Finset.range a, charge b (i+1) := by
      apply Finset.sum_le_sum
      intro i _
      unfold charge
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono hab)

theorem vertexSum_six (n : ℕ) : vertexSum (6*n) = 30*n^2 := by
  unfold vertexSum

  have len : 6*n = ((((n+n)+n)+n)+n)+n := by omega
  generalize hk : 6*n = k
  have split : k = ((((n+n)+n)+n)+n)+n := hk.symm.trans len
  rw [show Finset.range k = Finset.range (((((n+n)+n)+n)+n)+n) from congrArg Finset.range split]
  simp only [Finset.sum_range_add, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ Finset.range n, 30*n := by
      apply Finset.sum_congr rfl
      intro i hi
      have limit := Finset.mem_range.mp hi
      have low (a : ℕ) (ha : a ≤ 2*n) : charge k a = k-a := by unfold charge; omega
      have rise (a : ℕ) (ha : 2*n ≤ a) (hb : a ≤ 3*n) :
          charge k a = 2*a := by unfold charge; omega
      have fall (a : ℕ) (ha : 3*n ≤ a) (hb : a ≤ 4*n) :
          charge k a = 2*(k-a) := by unfold charge; omega
      have high (a : ℕ) (ha : 4*n ≤ a) (hb : a ≤ k) : charge k a = a := by unfold charge; omega
      simp only [low _ (show i+1 ≤ 2*n by omega),
        low _ (show n+i+1 ≤ 2*n by omega),
        rise _ (show 2*n ≤ (n+n)+i+1 by omega) (by omega),
        fall _ (show 3*n ≤ ((n+n)+n)+i+1 by omega) (by omega),
        high _ (show 4*n ≤ (((n+n)+n)+n)+i+1 by omega) (by omega),
        high _ (show 4*n ≤ ((((n+n)+n)+n)+n)+i+1 by omega) (by omega)]
      omega
    _ = _ := by simp [pow_two]; ring

theorem travel_error (r : ℕ) :
    |(travelBound r : ℝ) - (8/3 : ℝ) * (r:ℝ)^2| ≤ 20*(r:ℝ)+61 := by
  let n := r/6
  have lo : 6*n ≤ r := by dsimp [n]; omega
  have hi : r ≤ 6*(n+1) := by dsimp [n]; omega
  have left := vertexSum_mono lo
  have right := vertexSum_mono hi
  rw [vertexSum_six] at left right
  have l : 30*(n:ℝ)^2 ≤ (vertexSum r:ℝ) := by exact_mod_cast left
  have h : (vertexSum r:ℝ) ≤ 30*((n:ℝ)+1)^2 := by exact_mod_cast right
  have lr : 6*(n:ℝ) ≤ (r:ℝ) := by exact_mod_cast lo
  have ur : (r:ℝ) ≤ 6*((n:ℝ)+1) := by exact_mod_cast hi
  have ls := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 6*(n:ℝ)) lr 2
  have us := pow_le_pow_left₀ (Nat.cast_nonneg r : (0:ℝ) ≤ r) ur 2
  have tentLo : r*r ≤ 2*((r*r+1)/2) := by omega
  have tentHi : 2*((r*r+1)/2) ≤ r*r+1 := by omega
  have tl : (r:ℝ)*r ≤ 2*(((r*r+1)/2 : ℕ):ℝ) := by exact_mod_cast tentLo
  have th : 2*(((r*r+1)/2 : ℕ):ℝ) ≤ (r:ℝ)*r+1 := by exact_mod_cast tentHi
  simp only [travelBound,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> nlinarith

theorem travel_asymptotic :
    (fun r : ℕ => (travelBound r : ℝ) - (8/3 : ℝ) * (r:ℝ)^2)
      =O[atTop] (fun r : ℕ => (r:ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨81, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  linarith [travel_error r]

end HiddenDegree.DoubledTreeBill
