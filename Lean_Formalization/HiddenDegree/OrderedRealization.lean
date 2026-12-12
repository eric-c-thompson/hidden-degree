import HiddenDegree.CriticalValueRealization
import HiddenDegree.CriticalMatching
import Mathlib.Data.List.OfFn

namespace HiddenDegree.WalkRealization
open Polynomial Finset Set
noncomputable section

/-- When the last two spatial critical values descend, a polynomial of the
minimal prescribed degree has positive leading coefficient. -/
theorem positive_leading_of_final_descent {n : Nat} (p : ℝ[X])
    (x : Fin (n+2) → ℝ) (deg : p.natDegree = n+3) (mono : StrictMono x)
    (roots : p.derivative.roots = Finset.univ.val.map x)
    (down : p.eval (x (Fin.last (n+1))) < p.eval (x (Fin.last n).castSucc)) :
    0 < p.leadingCoeff := by
  classical
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  have ij : i < j := by change n < n+1; omega
  have hdeg := degree_derivative_eq p (by omega)
  have nz : p.derivative ≠ 0 := fun h => by
    have := natDegree_eq_zero_of_derivative_eq_zero h
    omega
  rw [degree_eq_natDegree nz] at hdeg
  have hd : p.derivative.natDegree = n+2 := by
    have he : p.derivative.natDegree = p.natDegree-1 := by exact_mod_cast hdeg
    omega
  have card : p.derivative.roots.card = p.derivative.natDegree := by simp [hd,roots]
  have factor : C p.derivative.leadingCoeff * (∏ t, (X - C (x t))) = p.derivative := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C card
    rw [roots,Multiset.map_map] at h
    exact h
  obtain ⟨z,hz,slope⟩ := exists_deriv_eq_slope p.eval (mono ij) p.continuousOn
    (fun _ _ => p.differentiableAt.differentiableWithinAt)
  rw [p.deriv] at slope
  have negative : p.derivative.eval z < 0 := slope.trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr down) (sub_pos.mpr (mono ij)))
  have earlier : 0 < ∏ t ∈ (Finset.univ.erase j), (z - x t) := by
    apply Finset.prod_pos
    intro t ht
    have ne : t ≠ j := (Finset.mem_erase.mp ht).1
    have lt : t < j := lt_of_le_of_ne (Fin.le_last t) ne
    have ti : t ≤ i := by
      change t.val ≤ n
      change t.val < n+1 at lt
      omega
    exact sub_pos.mpr ((mono.monotone ti).trans_lt hz.1)
  have hp : (∏ t, (z-x t)) < 0 := by
    rw [← Finset.prod_erase_mul _ (fun t => z-x t) (Finset.mem_univ j)]
    exact mul_neg_of_pos_of_neg earlier (sub_neg.mpr hz.2)
  have val : p.derivative.leadingCoeff * (∏ t, (z-x t)) < 0 := by
    rw [← factor] at negative
    simpa [eval_prod] using negative
  have pos := ((mul_neg_iff.mp val).resolve_right (fun h => hp.not_gt h.2)).1
  have hc := coeff_derivative p (n+2)
  rw [← hd,coeff_natDegree] at hc
  rw [hd,← deg,coeff_natDegree] at hc
  rw [hc] at pos
  exact ((mul_pos_iff.mp pos).resolve_right (fun h => by linarith [h.2])).1

end
end HiddenDegree.WalkRealization

namespace HiddenDegree.WalkRealization
open Polynomial PolynomialFibers CriticalMatching
noncomputable section

private theorem adjacent_values (vs : List Nat) (d : Bool) (alt : Alternates d vs) :
    (∀ i (hi : i+1 < vs.length), vs[i]'(by omega) ≠ vs[i+1]) ∧
    ∀ i (hi : i+2 < vs.length),
      ((vs[i+1]'(by omega) : ℝ) - vs[i]'(by omega)) *
        ((vs[i+2] : ℝ) - vs[i+1]'(by omega)) < 0 := by
  induction vs generalizing d with
  | nil => simp
  | cons a vs ih =>
    cases vs with
    | nil =>
      constructor <;> intro i hi <;> simp at hi
    | cons b bs =>
      obtain ⟨hn,ht⟩ := ih (!d) alt.2
      constructor
      · intro i hi
        cases i with
        | zero =>
          have h := alt.1
          cases d <;> simp_all [Alternates] <;> omega
        | succ i =>
          exact hn i (by simpa using hi)
      · intro i hi
        cases i with
        | zero =>
          cases bs with
          | nil => simp at hi
          | cons c cs =>
            have h := alt.1
            have h' := alt.2.1
            simp only [List.getElem_cons_zero,List.getElem_cons_succ]
            cases d
            · apply mul_neg_of_pos_of_neg
              · exact sub_pos.mpr (by exact_mod_cast (show a < b from h))
              · exact sub_neg.mpr (by exact_mod_cast (show c < b from h'))
            · apply mul_neg_of_neg_of_pos
              · exact sub_neg.mpr (by exact_mod_cast (show b < a from h))
              · exact sub_pos.mpr (by exact_mod_cast (show b < c from h'))
        | succ i => exact ht i (by simp only [List.length_cons] at hi ⊢; omega)

private theorem oriented_davis (m : Nat) (v : Fin m → ℝ)
    (neighbor : ∀ i j, i.val+1=j.val → v i ≠ v j)
    (turn : ∀ i j k, i.val+1=j.val → j.val+1=k.val → (v j-v i)*(v k-v j)<0)
    (desc : ∀ i j, i.val+1=j.val → j.val+1=m → v j < v i) :
    ∃ (p : ℝ[X]) (x : Fin m → ℝ), p.natDegree = m+1 ∧ StrictMono x ∧
      p.derivative.roots = Finset.univ.val.map x ∧ (∀ j, p.eval (x j)=v j) ∧ 0 < p.leadingCoeff := by
  classical
  match m with
  | 0 => exact ⟨X,Fin.elim0,by simp,fun i => Fin.elim0 i,by simp,fun j => Fin.elim0 j,by simp⟩
  | 1 =>
    let p : ℝ[X] := X^2 + C (v 0)
    have dp : p.derivative = C 2 * X := by simp [p,derivative_pow]
    refine ⟨p,fun _ => 0,by simp [p],?_,?_,?_,?_⟩
    · intro i j h
      exact False.elim (h.ne (Subsingleton.elim _ _))
    · rw [dp,roots_C_mul _ (by norm_num)]; simp
    · intro j
      simp [p,Subsingleton.elim j 0]
    · simp [p,leadingCoeff,coeff_X_pow]
  | n+2 =>
    obtain ⟨p,x,deg,mono,roots,values⟩ := CriticalValueRealization.davis _ v neighbor turn
    refine ⟨p,x,deg,mono,roots,values,positive_leading_of_final_descent p x deg mono roots ?_⟩
    simpa only [values] using desc (Fin.last n).castSucc (Fin.last (n+1)) rfl rfl

/-- Realize a list ending in a descent with upward right tail. The same
orientation works when the list contains zero or one critical value. -/
theorem realize_alternating_list (vs : List Nat) (d : Bool) (alt : Alternates d vs)
    (desc : ∀ i (hi : i+1 < vs.length), i+2 = vs.length → vs[i+1] < vs[i]'(by omega)) :
    ∃ (p : RealPolynomial) (xs : List ℝ), p.val.natDegree = vs.length+1 ∧
      xs.Pairwise (· < ·) ∧ (∀ x, p.val.derivative.eval x = 0 ↔ x ∈ xs) ∧
      xs.map p.val.eval = vs.map (fun t : Nat => (t:ℝ)) ∧ 0 < p.val.leadingCoeff := by
  classical
  let v (i : Fin vs.length) : ℝ := vs[i.val]
  obtain ⟨adj,triple⟩ := adjacent_values vs d alt
  obtain ⟨q,pts,deg,mono,roots,values,positive⟩ := oriented_davis vs.length v (by
    intro i j hij
    have h := adj i.val (by omega)
    dsimp [v]
    exact_mod_cast (show vs[i.val] ≠ vs[j.val] by simpa only [hij] using h)) (by
    intro i j k hij hjk
    have h := triple i.val (by omega)
    have hik : i.val+2 = k.val := by omega
    simpa only [v,hij,hik] using h) (by
    intro i j ij last
    have h := desc i.val (by omega) (by omega)
    dsimp [v]
    exact_mod_cast (show vs[j.val] < vs[i.val] by simpa only [ij] using h))
  let p : RealPolynomial := ⟨q,natDegree_pos_iff_degree_pos.mp (by omega)⟩
  refine ⟨p,List.ofFn pts,deg,List.pairwise_ofFn.mpr mono,?_,?_,positive⟩
  · intro z
    have nz : q.derivative ≠ 0 := by
      intro zero
      have := natDegree_eq_zero_of_derivative_eq_zero zero
      omega
    change q.derivative.IsRoot z ↔ _
    rw [← Polynomial.mem_roots nz,roots]
    simp [List.mem_ofFn]
  · change (List.ofFn pts).map q.eval = _
    rw [List.map_ofFn]
    have eq : q.eval ∘ pts = v := funext values
    rw [eq]
    exact List.ofFn_getElem_eq_map vs _

end
end HiddenDegree.WalkRealization
