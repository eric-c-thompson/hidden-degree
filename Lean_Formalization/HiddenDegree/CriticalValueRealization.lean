import HiddenDegree.GapRealization
import Mathlib.Order.Interval.Finset.Fin

/-! Recovery of the signed critical values from the positive increments. -/
namespace HiddenDegree.CriticalValueRealization
open Polynomial Finset Set CriticalGapPolynomial GapRealization
noncomputable section

def direction {n : Nat} (i : Fin n) : ℝ := (-1 : ℝ) ^ (n-i.val)

private theorem direction_sq {n : Nat} (i : Fin n) : direction i * direction i = 1 := by
  simp only [direction,← mul_pow,neg_mul_neg,one_mul,one_pow]

private theorem direction_step {n : Nat} {i j : Fin n} (h : i.val+1 = j.val) :
    direction j = -direction i := by
  have eq : n-i.val = (n-j.val)+1 := by omega
  simp [direction,eq,pow_succ]

private theorem derivative_sign {n : Nat} {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i)
    (i : Fin n) {z : ℝ} (low : node g i.castSucc < z) (high : z < node g i.succ) :
    0 < direction i * (gapPolynomial g).derivative.eval z := by
  classical
  let sign (j : Fin (n+1)) : ℝ := if i.val < j.val then -1 else 1
  have hprod : 0 < ∏ j : Fin (n+1), sign j * (z-node g j) := by
    apply Finset.prod_pos
    intro j _
    by_cases h : i.val < j.val
    · have hle : i.succ ≤ j := h
      have less := high.trans_le (node_monotone hg hle)
      simp [sign,h]; linarith
    · have hle : j ≤ i.castSucc := le_of_not_gt h
      have less := (node_monotone hg hle).trans_lt low
      simpa [sign,h] using sub_pos.mpr less
  have hset : Finset.univ.filter (fun j : Fin (n+1) => i.val < j.val) = Finset.Ioi i.castSucc := by
    ext j; simp; rfl
  have hsign : (∏ j : Fin (n+1), sign j) = direction i := by
    change (∏ j : Fin (n+1), if i.val < j.val then (-1:ℝ) else 1) = _
    rw [← Finset.prod_filter,hset,Finset.prod_const,Fin.card_Ioi]
    simp [direction]
  rw [Finset.prod_mul_distrib,hsign] at hprod
  simpa [gapPolynomial_derivative,criticalFactor,eval_prod] using hprod

theorem signed_increment {n : Nat} {g : Fin n → ℝ} (hg : ∀ i, 0 < g i) (i : Fin n) :
    direction i * ((gapPolynomial g).eval (node g i.succ) - (gapPolynomial g).eval (node g i.castSucc)) =
      valueGap g i := by
  let q := C (direction i) * gapPolynomial g
  have hlt : node g i.castSucc < node g i.succ := by rw [node_succ]; linarith [hg i]
  have mono : StrictMonoOn q.eval (Icc (node g i.castSucc) (node g i.succ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) q.continuousOn
    rw [interior_Icc]
    intro z hz
    simpa [q,q.deriv,derivative_C_mul] using derivative_sign (fun j => (hg j).le) i hz.1 hz.2
  have pos := mono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  have pos' : 0 < direction i * ((gapPolynomial g).eval (node g i.succ) -
      (gapPolynomial g).eval (node g i.castSucc)) := by
    simpa [q,mul_sub] using sub_pos.mpr pos
  calc
    _ = |direction i * ((gapPolynomial g).eval (node g i.succ) -
        (gapPolynomial g).eval (node g i.castSucc))| := (abs_of_pos pos').symm
    _ = _ := by simp [abs_mul,direction,valueGap]

def increment {n : Nat} (v : Fin (n+1) → ℝ) (i : Fin n) := v i.succ - v i.castSucc

/-- Adjacent values differ. Each successive pair of signed differences has
opposite signs. Values at nonadjacent positions may agree. -/
def Alternating {n : Nat} (v : Fin (n+1) → ℝ) : Prop :=
  (∀ i, increment v i ≠ 0) ∧
    ∀ i j, i.val+1 = j.val → increment v i * increment v j < 0

private theorem orient_increments {n : ℕ+} {v : Fin ((n:Nat)+1) → ℝ} (hv : Alternating v) :
    ∃ s : ℝ, (s=1 ∨ s= -1) ∧ ∀ i, 0 < (s * direction i) * increment v i := by
  let i₀ : Fin n := 0
  have nz : direction i₀ * increment v i₀ ≠ 0 := mul_ne_zero (by simp [direction]) (hv.1 _)
  let s : ℝ := if 0 < direction i₀ * increment v i₀ then 1 else -1
  have start : 0 < (s * direction i₀) * increment v i₀ := by
    dsimp [s]
    split_ifs with h
    · simpa using h
    · have := lt_of_le_of_ne (le_of_not_gt h) nz
      linarith
  refine ⟨s,by dsimp [s]; split <;> simp,?_⟩
  suffices aux : ∀ k : Nat, ∀ i : Fin n, i.val = k →
      0 < (s * direction i) * increment v i from fun i => aux i.val i rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    have eq : i = i₀ := Fin.ext hi
    exact eq.symm ▸ start
  | succ k prev =>
    intro b hb
    let a : Fin n := ⟨k,by omega⟩
    have adj : a.val + 1 = b.val := hb.symm
    have hdir : direction b = -direction a := direction_step adj
    have cross := hv.2 a b adj
    have ih := prev a rfl
    change 0 < (s * direction b) * increment v b
    rw [hdir,mul_neg,neg_mul]
    apply neg_pos.mpr
    rcases (mul_pos_iff.mp ih) with ⟨sa,va⟩ | ⟨sa,va⟩
    · exact mul_neg_of_pos_of_neg sa ((mul_neg_iff.mp cross).resolve_right (fun p => va.not_gt p.1)).2
    · exact mul_neg_of_neg_of_pos sa ((mul_neg_iff.mp cross).resolve_left (fun p => va.not_gt p.1)).2


/-- Realize any list with at least two critical values by a polynomial of the
specified degree. The equality of multisets includes every root multiplicity. -/
theorem realize_nontrivial (n : ℕ+) (v : Fin ((n:Nat)+1) → ℝ) (hv : Alternating v) :
    ∃ (p : ℝ[X]) (x : Fin ((n:Nat)+1) → ℝ), p.natDegree = (n:Nat)+2 ∧
      StrictMono x ∧ p.derivative.roots = Finset.univ.val.map x ∧
      ∀ j, p.eval (x j) = v j := by
  classical
  obtain ⟨g,hg,_,scale,hscale,gaps⟩ := prescribed_gap_ratios n (fun i => |increment v i|)
    (fun i => abs_pos.mpr (hv.1 i))
  obtain ⟨s,hs,hpos⟩ := orient_increments hv
  let P := gapPolynomial g
  let x := node g
  let a := s / scale
  let q := C a * P + C (v 0 - a * P.eval (x 0))
  have sn : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have an : a ≠ 0 := div_ne_zero sn hscale.ne'
  have ss : s*s=1 := by rcases hs with rfl | rfl <;> norm_num
  have xmono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr (fun i => by
    change node g i.castSucc < node g i.succ
    rw [node_succ]; linarith [hg i])
  have diffs (i : Fin n) :
      a * (P.eval (x i.succ) - P.eval (x i.castSucc)) = increment v i := by
    have orientation : (s * direction i) * increment v i = |increment v i| := by
      rw [← abs_of_pos (hpos i),abs_mul,abs_mul]
      have abss : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      simp [abss,direction,abs_pow]
    have h := signed_increment hg i
    rw [gaps i,← orientation] at h
    have nz : direction i ≠ 0 := by simp [direction]
    have h' : P.eval (x i.succ) - P.eval (x i.castSucc) = scale * s * increment v i := by
      apply mul_left_cancel₀ nz
      change direction i * ((gapPolynomial g).eval (node g i.succ) - (gapPolynomial g).eval (node g i.castSucc)) = _
      rw [h]
      ring
    rw [h']
    dsimp [a]
    field_simp [hscale.ne']
    simp only [pow_two,ss,one_mul]
  refine ⟨q,x,?_,xmono,?_,?_⟩
  · simp only [q,natDegree_add_C,natDegree_C_mul an]
    exact gapPolynomial_degree g
  · have dq : q.derivative = C a * criticalFactor g := by
      simp [q,P,derivative_add,gapPolynomial_derivative]
    rw [dq,roots_C_mul _ an]
    rw [criticalFactor,roots_prod _ _ (criticalFactor_monic g).ne_zero]
    simp only [roots_X_sub_C,Multiset.bind_singleton]
    rfl
  · intro j
    induction j using Fin.induction with
    | zero => simp [q]
    | succ i ih =>
      simp only [q,eval_add,eval_mul,eval_C] at ih ⊢
      have hi := diffs i
      unfold increment at hi
      linarith

/-- Davis's ordered critical-value theorem, including zero and one prescribed
critical point. The original adjacent and triple conditions impose no
restriction on pairs of nonadjacent values. -/
theorem davis (m : Nat) (v : Fin m → ℝ)
    (neighbor : ∀ i j, i.val+1=j.val → v i ≠ v j)
    (turn : ∀ i j k, i.val+1=j.val → j.val+1=k.val →
      (v j-v i)*(v k-v j)<0) :
    ∃ (p : ℝ[X]) (x : Fin m → ℝ), p.natDegree = m+1 ∧
      StrictMono x ∧ p.derivative.roots = Finset.univ.val.map x ∧
      ∀ j, p.eval (x j) = v j := by
  classical
  match m with
  | 0 =>
    refine ⟨X,Fin.elim0,by simp,fun i => Fin.elim0 i,by simp,fun j => Fin.elim0 j⟩
  | 1 =>
    let p : ℝ[X] := X^2 + C (v 0)
    have dp : p.derivative = C 2 * X := by simp [p,derivative_pow]
    refine ⟨p,fun _ => 0,by simp [p],?_,?_,?_⟩
    · intro i j h
      exact False.elim (h.ne (Subsingleton.elim _ _))
    · rw [dp,roots_C_mul _ (by norm_num)]
      simp
    · intro j
      have eq : j = 0 := Subsingleton.elim _ _
      simp [p,eq]
  | k+2 =>
    apply realize_nontrivial (⟨k+1,Nat.succ_pos k⟩ : ℕ+) v
    constructor
    · intro i
      exact sub_ne_zero.mpr (Ne.symm (neighbor i.castSucc i.succ rfl))
    · intro i j adj
      have eq : i.succ = j.castSucc := Fin.ext adj
      simpa only [increment,eq] using turn i.castSucc i.succ j.succ rfl (congrArg (·+1) adj)


end
end HiddenDegree.CriticalValueRealization
