import HiddenDegree.ContinuousRealization
import Mathlib.Data.Finset.Sort

namespace HiddenDegree.ContinuousTurns
open ContinuousBranches PolynomialFibers Set Polynomial BranchProfile
noncomputable section

private theorem one_turn {f : ℝ → ℝ} (xs : Fin 1 → ℝ) (cf : Continuous f) (tf : DivergentTails f)
    (gaps : OnGaps f (List.ofFn xs)) (turn : ∀ i, IsLocalExtr f (xs i)) :
    ∃ p : RealPolynomial, p.val.natDegree=2 ∧ counts f=counts p.val.eval := by
  classical
  let a : ℝ := if IsLocalMin f (xs 0) then 1 else -1
  have an : a≠0 := by dsimp [a]; split <;> norm_num
  let q : ℝ[X] := C a * X^2+C (f (xs 0))
  have degree : q.natDegree=2 := by simp [q,natDegree_C_mul an]
  let p : RealPolynomial := ⟨q,natDegree_pos_iff_degree_pos.mp (by omega)⟩
  let z : Fin 1 → ℝ := fun _ => 0
  have derivEq : q.derivative=C (2*a)*X := by simp [q,derivative_C_mul,derivative_pow]; ring
  have D : 2*a ≠ 0 := mul_ne_zero (by norm_num) an
  have roots : q.derivative.roots={0} := by rw [derivEq,roots_C_mul _ D]; simp
  have turn0 : IsLocalExtr q.eval 0 := simple_critical_turn p (by change q.derivative.roots.Nodup; simp [roots]) (by change 0∈q.derivative.roots; simp [roots])
  have gapsq : OnGaps q.eval (List.ofFn z) := by
    intro l r _ no
    apply CriticalLevels.monotone_branch p
    intro t ht eq
    have zt : t=0 := by
      have h : t∈q.derivative.roots := (Polynomial.mem_roots (by rw [derivEq]; simp [an])).mpr eq
      simpa [roots] using h
    exact no t (List.mem_ofFn.mpr ⟨0,zt.symm⟩) ht
  have branch := gapsq 0 1 (by norm_num) (by
    intro t mem h; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem; exact (lt_irrefl _ h.1))
  have kind := (endpoint_kinds (show (0:ℝ)<1 by norm_num) branch).1 turn0
  have same : IsLocalMin f (xs 0) ↔ IsLocalMin q.eval 0 := by
    rw [kind]; by_cases h : IsLocalMin f (xs 0) <;> simp [q,a,h]
  have mono (t : Fin 1 → ℝ) : StrictMono t := fun i j hij => False.elim (hij.ne (Subsingleton.elim i j))
  refine ⟨p,degree,matching (n := 0) cf q.continuous tf (divergent_polynomial p) (mono xs) (mono z)
    gaps gapsq turn (fun _ => turn0) ?_ same ?_⟩
  · intro i
    have e : i=0 := Fin.ext (by have := i.isLt; change i.val=0; omega)
    subst i
    change f (xs 0) = q.eval 0
    simp [q]
  · exact same

private theorem no_turns {f : ℝ → ℝ} (cont : Continuous f) (tails : DivergentTails f)
    (gaps : OnGaps f []) : ∃ p : RealPolynomial, p.val.natDegree=1 ∧ counts f=counts p.val.eval := by
  let p : RealPolynomial := ⟨X,by simp⟩
  refine ⟨p,by simp [p],?_⟩
  funext y
  have linear : counts p.val.eval y=1 := by simp [p,counts]
  rw [linear]
  obtain ⟨B,pos,profile⟩ := profile_beyond cont tails (xs := []) (by simp) gaps y
  obtain ⟨A,far⟩ := tails (|y|+|f 0|+1)
  let b := max A B + 1
  have bp : 0<b := by dsimp [b]; linarith [le_max_right A B]
  have bB : B≤b := by dsimp [b]; linarith [le_max_right A B]
  have bA : A≤b := by dsimp [b]; linarith [le_max_left A B]
  have lbig := far (-b) (by simpa [abs_of_pos bp] using bA)
  have rbig := far b (by simpa [abs_of_pos bp] using bA)
  have mon := gaps (-b) b (by linarith) (by simp)
  have aI : -b∈Icc (-b) b := ⟨le_rfl,by linarith⟩
  have bI : b∈Icc (-b) b := ⟨by linarith,le_rfl⟩
  have zI : (0:ℝ)∈Icc (-b) b := ⟨by linarith,bp.le⟩
  have sign {v : ℝ} (h : |y|+|f 0|+1 ≤ |v|) : (v<f 0 → v<y) ∧ (f 0<v → y<v) := by
    rcases le_total 0 v with pos | neg
    · rw [abs_of_nonneg pos] at h; constructor <;> intro lt <;> linarith [le_abs_self y,le_abs_self (f 0),abs_nonneg y,abs_nonneg (f 0)]
    · rw [abs_of_nonpos neg] at h; constructor <;> intro lt <;> linarith [neg_le_abs y,neg_le_abs (f 0),abs_nonneg y,abs_nonneg (f 0)]
  have hit : (f (-b)<y ∧ y<f b) ∨ (f b<y ∧ y<f (-b)) :=
    mon.elim (fun h => Or.inl ⟨(sign lbig).1 (h aI zI (neg_lt_zero.mpr bp)),(sign rbig).2 (h zI bI bp)⟩)
      (fun h => Or.inr ⟨(sign rbig).1 (h zI bI bp),(sign lbig).2 (h aI zI (neg_lt_zero.mpr bp))⟩)
  exact (profile (-b) b (neg_le_neg bB) bB).trans (by simp [traceCount,crossing,hit])

theorem realizing_continuous_map {f : ℝ → ℝ} (T : Finset ℝ) (cont : Continuous f) (tails : DivergentTails f)
    (extrema : ∀ x,x∈T ↔ IsLocalExtr f x) :
    ∃ p : RealPolynomial, p.val.natDegree=T.card+1 ∧ counts f=counts p.val.eval := by
  classical
  generalize card : T.card=n
  let xs := T.orderEmbOfFin card
  have covers (x) : x∈List.ofFn xs ↔ IsLocalExtr f x := by
    rw [← extrema,List.mem_ofFn]; change x∈Set.range xs ↔ _; rw [Finset.range_orderEmbOfFin]; rfl
  have gaps := on_gaps cont (fun x h => (covers x).mpr h)
  have turn (i) := (covers (xs i)).mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
  cases n with
  | zero => exact no_turns cont tails (by simpa using gaps)
  | succ n =>
    cases n with
    | zero => exact one_turn xs cont tails gaps turn
    | succ n => exact multiple_turns cont tails xs.strictMono gaps turn

/-- Proposition 2.2. The minimum is attained by a polynomial of minimum
degree, with actual local extrema counted once each. -/
theorem proposition_two_two {S : Finset Nat} (real : Realizable S) :
    sInf (costs S)=minimumDegree S real-1 ∧
    ∃ p : RealPolynomial, spectrum p=S ∧ p.val.natDegree=minimumDegree S real ∧
      (turnSet p).card=sInf (costs S) := by
  obtain ⟨f,T,cf,tf,turn,spec,size⟩ := attained real
  obtain ⟨q,d,matchCounts⟩ := realizing_continuous_map T cf tf turn
  have sq : spectrum q=S := by
    apply Finset.coe_injective
    rw [spectrum_as_range,← spec]
    congr 1
    exact (funext (fiberCount_eq_ncard q)).trans matchCounts.symm
  have low := minimumDegree_le real q sq
  have up := upper real
  have eq : sInf (costs S)=minimumDegree S real-1 := by omega
  obtain ⟨p,hs,hd⟩ := minimumDegree_attained real
  have mem := polynomial_cost p
  rw [hs] at mem
  have l := Nat.sInf_le mem
  have u := turns_le_degree p
  exact ⟨eq,p,hs,hd,by omega⟩

end
end HiddenDegree.ContinuousTurns
