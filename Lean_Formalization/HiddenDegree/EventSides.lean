import HiddenDegree.ContinuousPolarity
import HiddenDegree.PolynomialMidpoint
import HiddenDegree.MatchingContinuousProfiles
import Mathlib.Order.Interval.Set.Infinite

namespace HiddenDegree.EventSides
open PolynomialFibers ContinuousTurns ContinuousBranches CriticalLevels BranchProfile Set
open scoped Topology
noncomputable section

theorem exclusive_of_finite (f : ℝ → ℝ) (finite : ∀ y, {t | f t=y}.Finite) (x : ℝ) : ¬(IsLocalMin f x ∧ IsLocalMax f x) := by
  rintro ⟨lo,hi⟩
  have flat : {t : ℝ | f t=f x}∈𝓝 x :=
    Filter.mem_of_superset (Filter.inter_mem lo hi) (fun t h => le_antisymm h.2 h.1)
  obtain ⟨a,b,⟨l,r⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp flat
  exact (Ioo_infinite (l.trans r)) ((finite (f x)).subset sub)

theorem exclusive (p : RealPolynomial) (x : ℝ) : ¬(IsLocalMin p.val.eval x ∧ IsLocalMax p.val.eval x) :=
  exclusive_of_finite p.val.eval (fun y => fiber_finite p y) x

private def indicator (a b : ℝ) (c : ℝ) := if a=c ∧ b<a then 1 else 0

private theorem branch_left {l c r a b : ℝ} (lc : l<c) (cr : c<r) (ab : a≠b)
    (ha : OutsideOrCenter l c r a) (hb : OutsideOrCenter l c r b) :
    crossing l a b=crossing c a b+indicator a b c+indicator b a c := by
  rcases ha with h|h|h <;> rcases hb with g|g|g <;>
    unfold crossing indicator <;> split_ifs <;> first | rfl | omega | grind

private theorem branch_right {l c r a b : ℝ} (lc : l<c) (cr : c<r) (ab : a≠b)
    (ha : OutsideOrCenter l c r a) (hb : OutsideOrCenter l c r b) :
    crossing r a b=crossing c a b+indicator (-a) (-b) (-c)+indicator (-b) (-a) (-c) := by
  rcases ha with h|h|h <;> rcases hb with g|g|g <;>
    unfold crossing indicator <;> split_ifs <;> first | rfl | omega | grind

def minHit (f : ℝ → ℝ) (c x : ℝ) : Nat := by
  classical exact if f x=c ∧ IsLocalMin f x then 1 else 0

def maxHit (f : ℝ → ℝ) (c x : ℝ) : Nat := by
  classical exact if f x=c ∧ IsLocalMax f x then 1 else 0

private theorem charges (f : ℝ → ℝ) (sep : ∀ x, ¬(IsLocalMin f x ∧ IsLocalMax f x)) (c x y : ℝ) (ne : f x≠f y)
    (genuine : f x=c → IsLocalExtr f x)
    (kind : IsLocalExtr f x → (IsLocalMin f x ↔ f x<f y)) :
    indicator (f x) (f y) c=maxHit f c x ∧
    indicator (-f x) (-f y) (-c)=minHit f c x := by
  classical
  by_cases eq : f x=c
  · have e := genuine eq
    have small := kind e
    have high : IsLocalMax f x ↔ f y<f x := by
      constructor
      · intro m
        have notLow := fun (h : IsLocalMin f x) => sep x ⟨h,m⟩
        exact lt_of_le_of_ne (le_of_not_gt (fun h => notLow (small.mpr h))) ne.symm
      · intro h
        exact e.resolve_left (fun m => h.asymm (small.mp m))
    simp only [indicator,minHit,maxHit,neg_inj,neg_lt_neg_iff,high,small,and_self]
  · simp [indicator,minHit,maxHit,eq]

theorem local_branch_for (f : ℝ → ℝ) (sep : ∀ x, ¬(IsLocalMin f x ∧ IsLocalMax f x)) {l c r x y : ℝ} (lc : l<c) (cr : c<r) (xy : x<y)
    (mon : StrictMonoOn f (Icc x y) ∨ StrictAntiOn f (Icc x y))
    (xa : OutsideOrCenter l c r (f x)) (ya : OutsideOrCenter l c r (f y))
    (xt : f x=c → IsLocalExtr f x) (yt : f y=c → IsLocalExtr f y) :
    crossing l (f x) (f y)=crossing c (f x) (f y)+maxHit f c x+maxHit f c y ∧
    crossing r (f x) (f y)=crossing c (f x) (f y)+minHit f c x+minHit f c y := by
  have X : x∈Icc x y := ⟨le_rfl,xy.le⟩
  have Y : y∈Icc x y := ⟨xy.le,le_rfl⟩
  have ne : f x≠f y := mon.elim (fun h => (h X Y xy).ne) (fun h => (h X Y xy).ne.symm)
  have kind := endpoint_kinds xy mon
  obtain ⟨xm,xn⟩ := charges f sep c x y ne xt kind.1
  obtain ⟨ym,yn⟩ := charges f sep c y x ne.symm yt kind.2
  exact ⟨by rw [branch_left lc cr ne xa ya,xm,ym],by rw [branch_right lc cr ne xa ya,xn,yn]⟩

def minimumAt (p : RealPolynomial) (c x : ℝ) := minHit p.val.eval c x
def maximumAt (p : RealPolynomial) (c x : ℝ) := maxHit p.val.eval c x

theorem local_branch (p : RealPolynomial) {l c r x y : ℝ} (lc : l<c) (cr : c<r) (xy : x<y)
    (mon : StrictMonoOn p.val.eval (Icc x y) ∨ StrictAntiOn p.val.eval (Icc x y))
    (xa : OutsideOrCenter l c r (p.val.eval x)) (ya : OutsideOrCenter l c r (p.val.eval y))
    (xt : p.val.eval x=c → IsLocalExtr p.val.eval x) (yt : p.val.eval y=c → IsLocalExtr p.val.eval y) :
    crossing l (p.val.eval x) (p.val.eval y)=crossing c (p.val.eval x) (p.val.eval y)+maximumAt p c x+maximumAt p c y ∧
    crossing r (p.val.eval x) (p.val.eval y)=crossing c (p.val.eval x) (p.val.eval y)+minimumAt p c x+minimumAt p c y :=
  local_branch_for p.val.eval (exclusive p) lc cr xy mon xa ya xt yt

end
end HiddenDegree.EventSides
