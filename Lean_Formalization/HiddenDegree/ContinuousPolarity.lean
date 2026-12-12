import HiddenDegree.ContinuousTurns
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Algebra.Polynomial.FieldDivision
import HiddenDegree.CriticalValueRealization

namespace HiddenDegree.ContinuousTurns
open PolynomialFibers Set Polynomial ContinuousBranches
open scoped Topology
noncomputable section

/-- The behavior at either end of a monotone branch detects whether the
endpoint is a local minimum. Each implication uses genuine extrema. -/
theorem endpoint_kinds {f : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (mon : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) :
    (IsLocalExtr f a → (IsLocalMin f a ↔ f a < f b)) ∧
    (IsLocalExtr f b → (IsLocalMin f b ↔ f b < f a)) := by
  have nearA (s : Set ℝ) (mem : s∈𝓝 a) : ∃ z∈s, z∈Ioo a b := by
    obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp mem
    obtain ⟨z,az,zb⟩ := exists_between (lt_min ab ar)
    exact ⟨z,sub ⟨la.trans az,zb.trans_le (min_le_right ..)⟩,az,zb.trans_le (min_le_left ..)⟩
  have nearB (s : Set ℝ) (mem : s∈𝓝 b) : ∃ z∈s, z∈Ioo a b := by
    obtain ⟨l,r,⟨lb,br⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp mem
    obtain ⟨z,az,zb⟩ := exists_between (max_lt ab lb)
    exact ⟨z,sub ⟨(le_max_right ..).trans_lt az,zb.trans br⟩,(le_max_left ..).trans_lt az,zb⟩
  have A : a∈Icc a b := ⟨le_rfl,ab.le⟩
  have B : b∈Icc a b := ⟨ab.le,le_rfl⟩
  rcases mon with h | h
  · refine ⟨fun turn => ⟨fun _ => h A B ab,fun _ => turn.resolve_right ?_⟩,fun _ => ⟨?_,fun bad => False.elim ((h A B ab).asymm bad)⟩⟩
    · intro hi
      obtain ⟨z,hz,az,zb⟩ := nearA {x | f x≤f a} hi
      exact (h A ⟨az.le,zb.le⟩ az).not_ge hz
    · intro lo
      obtain ⟨z,hz,az,zb⟩ := nearB {x | f b≤f x} lo
      exact False.elim ((h ⟨az.le,zb.le⟩ B zb).not_ge hz)
  · refine ⟨fun _ => ⟨?_,fun bad => False.elim ((h A B ab).asymm bad)⟩,fun turn => ⟨fun _ => h A B ab,fun _ => turn.resolve_right ?_⟩⟩
    · intro lo
      obtain ⟨z,hz,az,zb⟩ := nearA {x | f a≤f x} lo
      exact False.elim ((h A ⟨az.le,zb.le⟩ az).not_ge hz)
    · intro hi
      obtain ⟨z,hz,az,zb⟩ := nearB {x | f x≤f b} hi
      exact (h ⟨az.le,zb.le⟩ B zb).not_ge hz

theorem gap_indices {f : ℝ → ℝ} {n : Nat} {xs : Fin n → ℝ}
    (order : StrictMono xs) (gaps : OnGaps f (List.ofFn xs))
    (i j : Fin n) (next : i.val+1=j.val) :
    StrictMonoOn f (Icc (xs i) (xs j)) ∨ StrictAntiOn f (Icc (xs i) (xs j)) := by
  apply gaps _ _ (order (show i<j by change i.val<j.val; omega))
  intro t mem ht
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
  have l := order.lt_iff_lt.mp ht.1
  have r := order.lt_iff_lt.mp ht.2
  change i.val<k.val at l
  change k.val<j.val at r
  omega

theorem adjacent_ne {f : ℝ → ℝ} {n : Nat} {xs : Fin n → ℝ}
    (order : StrictMono xs) (gaps : OnGaps f (List.ofFn xs))
    (i j : Fin n) (next : i.val+1=j.val) : f (xs i) ≠ f (xs j) := by
  have lt := order (show i<j by change i.val<j.val; omega)
  have sep := gap_indices order gaps i j next
  exact sep.elim (fun h => (h (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt).ne)
    (fun h => (h (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt).ne')

/-- A simple derivative zero is an actual turn, by the second derivative test. -/
theorem simple_critical_turn (p : RealPolynomial) (nodup : p.val.derivative.roots.Nodup)
    {z : ℝ} (mem : z∈p.val.derivative.roots) : IsLocalExtr p.val.eval z := by
  classical
  have nz : p.val.derivative≠0 := by intro h; simp [h] at mem
  have first := (Polynomial.mem_roots nz).mp mem
  have one := Multiset.count_eq_one_of_mem nodup mem
  rw [Polynomial.count_roots] at one
  have second : p.val.derivative.derivative.eval z ≠ 0 := fun e => by
    have h := (one_lt_rootMultiplicity_iff_isRoot nz).mpr ⟨first,e⟩
    omega
  have der : deriv p.val.eval z=0 := by simpa only [p.val.deriv] using first
  have derivFun : deriv p.val.eval=p.val.derivative.eval := funext (fun x => by rw [p.val.deriv])
  have dd : deriv (deriv p.val.eval) z≠0 := by rw [derivFun,p.val.derivative.deriv]; exact second
  rcases lt_or_gt_of_ne dd with neg | pos
  · exact Or.inr (isLocalMax_of_deriv_deriv_neg neg der p.val.continuous.continuousAt)
  · exact Or.inl (isLocalMin_of_deriv_deriv_pos pos der p.val.continuous.continuousAt)

end
end HiddenDegree.ContinuousTurns
