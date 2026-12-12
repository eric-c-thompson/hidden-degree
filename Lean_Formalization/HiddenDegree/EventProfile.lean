import HiddenDegree.CriticalMatching
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Fiber counts predicted by the matched critical events at individual real
ordinates. Each event contributes once at its level and twice above it. -/
namespace HiddenDegree.EventProfile
open Walk CriticalMatching
noncomputable section

def weight (y : ℝ) (i : Nat) : ℤ := if y < i then 0 else if y = i then 1 else 2
def weightSum (y : ℝ) (xs : List Nat) : ℤ := (xs.map (weight y)).sum

def walkProfile (ε : Nat) : Nat → Nat → List Nat → ℝ → Nat
  | _, h, [], _ => ε + 2*h
  | i, h, k::ks, y =>
    if y < i then ε + 2*h else if y = i then ε+h+k else walkProfile ε (i+1) k ks y

private theorem weightSum_replicate (y : ℝ) (n i : Nat) :
    weightSum y (List.replicate n i) = (n:ℤ) * weight y i := by
  induction n with
  | zero => simp [weightSum]
  | succ n ih =>
    simp only [List.replicate_succ,weightSum,List.map_cons,List.sum_cons, Nat.cast_succ] at ih ⊢
    rw [ih,add_mul,one_mul,add_comm]

private theorem event_weights_before (i h : Nat) (ks : List Nat) (y : ℝ) (hy : y < i) :
    weightSum y (birthLevels i h ks) = 0 ∧ weightSum y (deathLevels i h ks) = 0 := by
  induction ks generalizing i h with
  | nil => simp [birthLevels,deathLevels,weightSum]
  | cons k ks ih =>
    have later := ih (i+1) k (by push_cast; linarith)
    have zero : weight y i = 0 := by simp [weight,hy]
    have append (a b : List Nat) : weightSum y (a++b) = weightSum y a + weightSum y b := by
      simp [weightSum]
    simp [birthLevels,deathLevels,append,weightSum_replicate,zero,later]

theorem walkProfile_event_balance (ε i h : Nat) (ks : List Nat) (y : ℝ) :
    (walkProfile ε i h ks y : ℤ) = ε + 2*(h:ℤ) +
      weightSum y (birthLevels i h ks) - weightSum y (deathLevels i h ks) := by
  induction ks generalizing i h with
  | nil => simp [walkProfile,birthLevels,deathLevels,weightSum]
  | cons k ks ih =>
    have append (a b : List Nat) : weightSum y (a++b) = weightSum y a + weightSum y b := by
      simp [weightSum]
    simp only [walkProfile,birthLevels,deathLevels,append,weightSum_replicate]
    rcases lt_trichotomy y (i:ℝ) with hy | rfl | hy
    · have later := event_weights_before (i+1) k ks y (by push_cast; linarith)
      simp [hy,weight,later]
    · have later := event_weights_before (i+1) k ks i (by push_cast; linarith)
      simp only [lt_irrefl,if_false,if_true,weight,later.1,later.2,mul_one,add_zero,
        Nat.cast_add]
      omega
    · simp only [if_neg hy.not_gt,if_neg hy.ne',weight,mul_two,ih]
      omega

/-- The full image of the profile is exactly the emission set. Each
emission already has a witnessing ordinate strictly above the preceding level. -/
theorem emitted_iff_profile (ε i h : Nat) (ks : List Nat) (n : Nat) :
    n ∈ emissions ε h ks ↔ ∃ y : ℝ, (i:ℝ)-1 < y ∧ walkProfile ε i h ks y = n := by
  induction ks generalizing i h with
  | nil =>
    simp only [emissions,List.mem_singleton,walkProfile]
    constructor
    · rintro rfl; exact ⟨i,by linarith,rfl⟩
    · rintro ⟨_,_,h⟩; exact h.symm
  | cons k ks ih =>
    simp only [emissions,List.mem_cons]
    constructor
    · rintro (rfl | rfl | hn)
      · refine ⟨(i:ℝ)-1/2,by linarith,?_⟩
        simp [walkProfile]
      · exact ⟨i,by linarith,by simp [walkProfile]⟩
      · obtain ⟨y,hy,eq⟩ := (ih (i+1) k).mp hn
        have hgt : (i:ℝ) < y := by push_cast at hy; linarith
        exact ⟨y,by linarith,by simp [walkProfile,hgt.not_gt,hgt.ne',eq]⟩
    · rintro ⟨y,_,rfl⟩
      rcases lt_trichotomy y (i:ℝ) with hy | rfl | hy
      · exact Or.inl (by simp [walkProfile,hy])
      · exact Or.inr (Or.inl (by simp [walkProfile]))
      · apply Or.inr ∘ Or.inr
        apply (ih (i+1) k).mpr
        exact ⟨y,by push_cast; linarith,by simp [walkProfile,hy.not_gt,hy.ne']⟩

/-- Every ordinate contributes a label, including all ordinates on the
unbounded lower tail. Together the two lemmas give equality of the ranges. -/
theorem profile_mem_emissions (ε i h : Nat) (ks : List Nat) (y : ℝ) :
    walkProfile ε i h ks y ∈ emissions ε h ks := by
  induction ks generalizing i h with
  | nil => simp [walkProfile,emissions]
  | cons k ks ih =>
    simp only [walkProfile,emissions,List.mem_cons]
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (ih _ _))

end
end HiddenDegree.EventProfile
