import HiddenDegree.PositiveDefect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact conditional forms of the quantitative progression-free inputs.
The input estimates appear as parameters of the two implication theorems. -/
namespace HiddenDegree.EntryRates
open Filter Asymptotics PositiveDefect Routing
noncomputable section

def bloomRate (M : Nat) : ℝ := (Real.log (M:ℝ))^(1/9:ℝ)
def raghavanRate (M : Nat) : ℝ := (Real.log (M:ℝ))^(1/6:ℝ)/Real.log (Real.log (M:ℝ))

def RothEstimate (g : Nat → ℝ) (c : ℝ) : Prop :=
  (fun M : Nat => (rothNumberNat M:ℝ)) =O[atTop] (fun M : Nat => (M:ℝ)*Real.exp (-c*g M))

theorem bloom_sisask (c : ℝ) (pos : 0 < c) (input : RothEstimate bloomRate c) :
    ∃ c' > (0:ℝ), ∀ᶠ M : Nat in atTop, (maximum M:ℝ) ≤ (M:ℝ)^2*Real.exp (-c'*bloomRate M) := by
  obtain ⟨K,hK,bound⟩ := (PositiveDefect.transfer (fun M => Real.exp (-c*bloomRate M)) input).1.exists_pos
  have grows : Tendsto bloomRate atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/9)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have half : 0 < c/2 := by positivity
  have huge := (Real.tendsto_exp_atTop.comp (grows.const_mul_atTop half)).eventually_ge_atTop K
  refine ⟨c/2,half,?_⟩
  filter_upwards [bound.bound,huge] with M size large
  change K ≤ Real.exp ((c/2)*bloomRate M) at large
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,abs_of_nonneg (by positivity)] at size
  calc (maximum M:ℝ) ≤ K*((M:ℝ)^2*Real.exp (-c*bloomRate M)) := size
       _ ≤ Real.exp ((c/2)*bloomRate M)*((M:ℝ)^2*Real.exp (-c*bloomRate M)) :=
         mul_le_mul_of_nonneg_right large (by positivity)
       _ = (M:ℝ)^2*Real.exp ((c/2)*bloomRate M + -c*bloomRate M) := by rw [Real.exp_add]; ring
       _ = _ := by congr 2; ring

theorem raghavan (c : ℝ) (pos : 0 < c) (input : RothEstimate raghavanRate c) :
    ∃ c' > (0:ℝ),
      (fun M => (maximum M:ℝ)) =O[atTop] (fun M : Nat => (M:ℝ)^2*Real.exp (-c'*raghavanRate M)) ∧
      (fun M => (maxRoutingError M:ℝ)) =O[atTop] (fun M : Nat => (M:ℝ)^2*Real.exp (-c'*raghavanRate M)) ∧
      (fun M => (maxTreeWeight M:ℝ)) =O[atTop] (fun M : Nat => (M:ℝ)^2*Real.exp (-c'*raghavanRate M)) :=
  ⟨c,pos, PositiveDefect.transfer _ input⟩

end
end HiddenDegree.EntryRates
