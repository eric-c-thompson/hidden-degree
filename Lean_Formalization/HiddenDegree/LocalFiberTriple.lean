import HiddenDegree.EventTrace
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace HiddenDegree.EventSides
open PolynomialFibers ContinuousBranches ContinuousTurns CriticalLevels BranchProfile Set
noncomputable section
open scoped Classical

def minima (p : RealPolynomial) (c : ℝ) := (fiber p c).filter (IsLocalMin p.val.eval)
def maxima (p : RealPolynomial) (c : ℝ) := (fiber p c).filter (IsLocalMax p.val.eval)
def other (p : RealPolynomial) (c : ℝ) := (fiber p c).filter (fun x => ¬IsLocalExtr p.val.eval x)

theorem central_partition (p : RealPolynomial) (c : ℝ) :
    fiberCount p c=(other p c).card+(minima p c).card+(maxima p c).card := by
  classical
  let F := fiber p c
  have one (x : ℝ) : (1:Nat)=(if ¬IsLocalExtr p.val.eval x then 1 else 0)+
      (if IsLocalMin p.val.eval x then 1 else 0)+(if IsLocalMax p.val.eval x then 1 else 0) := by
    have dis := exclusive p x
    by_cases low : IsLocalMin p.val.eval x
    · have no : ¬IsLocalMax p.val.eval x := fun h => dis ⟨low,h⟩
      have e : IsLocalExtr p.val.eval x := Or.inl low
      simp [low,no,e]
    · by_cases high : IsLocalMax p.val.eval x
      · have e : IsLocalExtr p.val.eval x := Or.inr high
        simp [low,high,e]
      · have no : ¬IsLocalExtr p.val.eval x := fun e => e.elim low high
        simp [low,high,no]
  have sum := Finset.sum_congr (s₁ := F) rfl (fun x _ => one x)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,
    smul_eq_mul,mul_one,Nat.cast_id] at sum
  exact sum

private theorem sum_filter (xs : List ℝ) (nd : xs.Nodup) (P : ℝ → Prop) [DecidablePred P] :
    (xs.map (fun x => if P x then 1 else 0)).sum=(xs.toFinset.filter P).card := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    by_cases yes : P x <;> simp [yes,ih rest,Finset.filter_insert,fresh,Nat.add_comm]

theorem triple_in_band (p : RealPolynomial) {l c r : ℝ} (lc : l<c) (cr : c<r)
    (iso : ∀ x,p.val.derivative.eval x=0 → OutsideOrCenter l c r (p.val.eval x)) :
    fiberCount p l=(other p c).card+2*(maxima p c).card ∧
    fiberCount p c=(other p c).card+(minima p c).card+(maxima p c).card ∧
    fiberCount p r=(other p c).card+2*(minima p c).card := by
  classical
  obtain ⟨B,pos,L,R,all⟩ := enclosing_interval p l c r
  let T := (turnSet p).filter (fun x => -B<x ∧ x<B)
  let xs := T.sort (·≤·)
  have mem (x : ℝ) : x∈xs ↔ IsLocalExtr p.val.eval x ∧ -B<x ∧ x<B := by
    simp [xs,T,mem_turnSet]
  have order : xs.Pairwise (·<·) := Finset.sort_sorted_lt _
  have ab : -B<B := by linarith
  have turns (x : ℝ) (hx : x∈xs) := ((mem x).mp hx).1
  have inside (x : ℝ) (hx : x∈xs) : x∈Ioo (-B) B := ((mem x).mp hx).2
  have outside (x : ℝ) (hx : x∈xs) : OutsideOrCenter l c r (p.val.eval x) := by
    apply iso
    simpa only [p.val.deriv] using (turns x hx).deriv_eq_zero
  have everywhere := on_gaps p.val.continuous (xs := (turnSet p).toList)
    (fun x h => Finset.mem_toList.mpr ((mem_turnSet p x).mpr h))
  have intervals (u v : ℝ) (au : -B≤u) (uv : u<v) (vb : v≤B) (no : ∀ z∈xs,z∉Ioo u v) := everywhere u v uv (by
    intro z hz hin
    exact no z ((mem z).mpr ⟨(mem_turnSet p z).mp (Finset.mem_toList.mp hz),au.trans_lt hin.1,hin.2.trans_le vb⟩) hin)
  have profile (z : ℝ) (pick : z=l ∨ z=c ∨ z=r) :
      fiberCount p z=traceCount z (p.val.eval (-B)) (xs.map p.val.eval) (p.val.eval B) := by
    obtain ⟨F,hF,count⟩ := ordered p.val.continuous order ab inside intervals z
    have eq : F=openFiber p (-B) B z := Finset.ext (fun x => (hF x).trans mem_openFiber.symm)
    rwa [eq,all z pick] at count
  have middle (x : ℝ) (hx : p.val.eval x=c) : -B<x ∧ x<B := by
    have h := (mem_fiber p x c).mpr hx
    rw [←all c (Or.inr (Or.inl rfl))] at h
    exact (mem_openFiber.mp h).2
  have count (P : ℝ → Prop) [DecidablePred P] (extr : ∀ x,P x → IsLocalExtr p.val.eval x) :
      (xs.map (fun x => if p.val.eval x=c ∧ P x then 1 else 0)).sum=((fiber p c).filter P).card := by
    rw [sum_filter xs (Finset.sort_nodup ..)]
    congr 1
    ext x
    simp only [Finset.mem_filter,List.mem_toFinset,mem,mem_fiber]
    constructor
    · tauto
    · rintro ⟨val,hp⟩; exact ⟨⟨extr x hp,middle x val⟩,val,hp⟩
  have mn : (xs.map (minimumAt p c)).sum=(minima p c).card :=
    count _ (fun _ => Or.inl)
  have mx : (xs.map (maximumAt p c)).sum=(maxima p c).card :=
    count _ (fun _ => Or.inr)
  have nowhere {z : ℝ} (ext : z<l ∨ r<z) : z≠c := by rcases ext with h|h <;> linarith
  have classify {z : ℝ} (ext : z<l ∨ r<z) : OutsideOrCenter l c r z := ext.imp_right Or.inr
  obtain ⟨left,center,right⟩ := trace_three p lc cr xs ab order inside turns outside
    (classify L) (classify R) (fun h => False.elim (nowhere L h)) (fun h => False.elim (nowhere R h)) intervals
  dsimp only at left center right
  simp only [mn,mx,minimumAt,maximumAt,minHit,maxHit,nowhere L,nowhere R,false_and,if_false,Nat.add_zero] at left right center
  rw [←profile l (Or.inl rfl)] at left
  rw [←profile c (Or.inr (Or.inl rfl))] at center
  rw [←profile r (Or.inr (Or.inr rfl))] at right
  have partition := central_partition p c
  exact ⟨by omega,partition,by omega⟩

/-- The two neighboring ordinates vary independently throughout one punctured neighborhood. -/
theorem local_fiber_triple (p : RealPolynomial) (c : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l∈Ioo (c-δ) c, ∀ r∈Ioo c (c+δ),
      fiberCount p l=(other p c).card+2*(maxima p c).card ∧
      fiberCount p c=(other p c).card+(minima p c).card+(maxima p c).card ∧
      fiberCount p r=(other p c).card+2*(minima p c).card := by
  obtain ⟨δ,hδ,isol⟩ := isolated_critical_values p c
  refine ⟨δ,hδ,?_⟩
  intro l hl r hr
  apply triple_in_band p hl.2 hr.1
  intro x hx
  rcases isol x hx with e|far
  · exact Or.inr (Or.inl e)
  · rcases le_or_gt (p.val.eval x) c with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at far; exact Or.inl (by linarith [hl.1])
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at far; exact Or.inr (Or.inr (by linarith [hr.2]))

end
end HiddenDegree.EventSides
