import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith

/-! Face-preserving simplex maps and the inverse critical-value problem. -/
namespace HiddenDegree.SimplexRealization
open Finset

noncomputable section

/-- A fixed-point theorem on this simplex suffices to hit every strictly
positive target of a continuous map preserving each coordinate face. -/
theorem hits_interior_of_fixed_point {ι : Type*} [Fintype ι]
    (fixed : ∀ f : stdSimplex ℝ ι → stdSimplex ℝ ι, Continuous f → ∃ x, f x = x)
    (F : stdSimplex ℝ ι → stdSimplex ℝ ι) (hF : Continuous F)
    (faces : ∀ x i, x.val i = 0 → (F x).val i = 0)
    (t : stdSimplex ℝ ι) (ht : ∀ i, 0 < t.val i) :
    ∃ x : stdSimplex ℝ ι, (∀ i, 0 < x.val i) ∧ F x = t := by
  classical
  let raw (x : stdSimplex ℝ ι) (i : ι) := x.val i + t.val i - (F x).val i
  let clipped (x : stdSimplex ℝ ι) (i : ι) := max (raw x i) 0
  let total (x : stdSimplex ℝ ι) := ∑ i, clipped x i
  have sum_raw (x : stdSimplex ℝ ι) : ∑ i, raw x i = 1 := by
    simp only [raw,Finset.sum_sub_distrib,Finset.sum_add_distrib,x.property.2,t.property.2,
      (F x).property.2]; norm_num
  have positive (x : stdSimplex ℝ ι) : 0 < total x := by
    have bound : (∑ i, raw x i) ≤ total x := Finset.sum_le_sum (fun i _ => le_max_left _ _)
    linarith [sum_raw x]
  let g (x : stdSimplex ℝ ι) : stdSimplex ℝ ι :=
    ⟨fun i => clipped x i / total x, fun i => div_nonneg (le_max_right _ _) (positive x).le,
      by simp only [div_eq_mul_inv,← Finset.sum_mul]; exact mul_inv_cancel₀ (positive x).ne'⟩
  have coord (i : ι) : Continuous (fun x : stdSimplex ℝ ι => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hclip (i : ι) : Continuous (fun x => clipped x i) :=
    (((coord i).add continuous_const).sub ((coord i).comp hF)).max continuous_const
  have htotal : Continuous total := continuous_finset_sum _ (fun i _ => hclip i)
  have hg : Continuous g :=
    (continuous_pi (fun i => (hclip i).div htotal (fun x => (positive x).ne'))).subtype_mk _
  obtain ⟨x,eq⟩ := fixed g hg
  have scale (i : ι) : clipped x i = x.val i * total x :=
    (div_eq_iff (positive x).ne').mp (congrArg (fun z : stdSimplex ℝ ι => z.val i) eq)
  have nonzero (i : ι) : 0 < x.val i := by
    by_contra! h
    have z := le_antisymm h (x.property.1 i)
    have w := scale i
    simp only [clipped,raw,z,faces x i z,zero_add,sub_zero,zero_mul,max_eq_left (ht i).le] at w
    exact (ht i).ne' w
  have no_clip (i : ι) : clipped x i = raw x i := by
    have pos : 0 < clipped x i := (scale i).symm ▸ mul_pos (nonzero i) (positive x)
    exact max_eq_left (by by_contra! neg; simp [clipped,max_eq_right neg.le] at pos)
  have one : total x = 1 := by
    rw [← sum_raw x]
    exact Finset.sum_congr rfl (fun i _ => no_clip i)
  refine ⟨x,nonzero,Subtype.ext (funext (fun i => ?_))⟩
  have hi := scale i
  rw [no_clip i,one,mul_one] at hi
  dsimp [raw] at hi
  linarith

end
end HiddenDegree.SimplexRealization
