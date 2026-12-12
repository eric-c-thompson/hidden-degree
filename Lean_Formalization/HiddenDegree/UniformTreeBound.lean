import HiddenDegree.SpanningTrees
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! The uniform qualitative spanning-tree estimate of Theorem 3.2. -/
namespace HiddenDegree.MidpointGraphs
open Filter Asymptotics

theorem reachable_tree_bound {r : Nat} (A : List Nat) (zero : 0 ∈ A)
    (cap : ∀ a ∈ A, a ≤ 2*r) :
    mst (reachableGraph A) ≤ (2 * rothNumberNat (r+1) - 1)*r := by
  have heights (x) (hx : x ∈ vertices A) : x ≤ r := by
    have h := cap _ (mem_vertices.mp hx).formal
    omega
  have m := mst_le heights (reachable_connected zero)
  have ind := indepNum_le_roth heights _ (reachable_midpoint_closed A)
  exact m.trans (Nat.mul_le_mul_right r (by omega))

/-- The threshold depends only on ε and applies to every normalized label set
at the given cap, including every realizable odd spectrum of maximum 2r+1. -/
theorem reachable_tree_uniform_subquadratic (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ r : Nat in atTop, ∀ A : List Nat, 0 ∈ A → (∀ a ∈ A, a ≤ 2*r) →
      (mst (reachableGraph A) : ℝ) ≤ ε * (r : ℝ)^2 := by
  have small := (isLittleO_iff.mp rothNumberNat_isLittleO_id) (show 0 < ε/4 by positivity)
  simp only [RCLike.norm_natCast, eventually_atTop] at small
  obtain ⟨N,hN⟩ := small
  apply eventually_atTop.mpr
  refine ⟨max N 1,?_⟩
  intro r hr A zero cap
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (le_trans (le_max_right N 1) hr)
  have h := hN (r+1) (by omega)
  push_cast at h
  have bound := reachable_tree_bound A zero cap
  have coarser : mst (reachableGraph A) ≤ (2 * rothNumberNat (r+1))*r :=
    bound.trans (Nat.mul_le_mul_right r (Nat.sub_le ..))
  have realBound : (mst (reachableGraph A) : ℝ) ≤ 2 * (rothNumberNat (r+1) : ℝ) * r := by
    exact_mod_cast coarser
  calc (mst (reachableGraph A) : ℝ) ≤ 2 * (rothNumberNat (r+1) : ℝ) * r := realBound
       _ ≤ 2 * ((ε/4) * (r+1 : ℝ)) * r := by gcongr
       _ ≤ ε * (r : ℝ)^2 := by
         nlinarith [mul_nonneg (mul_nonneg positive.le (Nat.cast_nonneg r)) (sub_nonneg.mpr r1)]

end HiddenDegree.MidpointGraphs
