import HiddenDegree.ContinuousMatching

namespace HiddenDegree.ContinuousTurns
open ContinuousBranches PolynomialFibers Set Polynomial
noncomputable section

theorem alternating_values {f : ℝ → ℝ} {n : Nat} {xs : Fin n → ℝ}
    (order : StrictMono xs) (gaps : OnGaps f (List.ofFn xs)) (turn : ∀ i, IsLocalExtr f (xs i))
    (i j k : Fin n) (ij : i.val+1=j.val) (jk : j.val+1=k.val) :
    (f (xs j)-f (xs i))*(f (xs k)-f (xs j))<0 := by
  have l := order (show i<j by change i.val<j.val; omega)
  have r := order (show j<k by change j.val<k.val; omega)
  have m := (endpoint_kinds l (gap_indices order gaps i j ij)).2 (turn j)
  have m' := (endpoint_kinds r (gap_indices order gaps j k jk)).1 (turn j)
  have different := adjacent_ne order gaps j k jk
  rcases lt_or_gt_of_ne (adjacent_ne order gaps i j ij) with up | down
  · have u : f (xs k)<f (xs j) := lt_of_le_of_ne (le_of_not_gt (fun h => up.asymm (m.mp (m'.mpr h)))) different.symm
    exact mul_neg_of_pos_of_neg (sub_pos.mpr up) (sub_neg.mpr u)
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr down) (sub_pos.mpr (m'.mp (m.mpr down)))

/-- Match every fiber of a continuous map with at least two turns. Adjacent
critical ordinates fix which of the two endpoint turns are minima. -/
theorem multiple_turns {f : ℝ → ℝ} {n : Nat} {xs : Fin (n+2) → ℝ}
    (cont : Continuous f) (tails : DivergentTails f) (order : StrictMono xs)
    (gaps : OnGaps f (List.ofFn xs)) (turn : ∀ i, IsLocalExtr f (xs i)) :
    ∃ p : RealPolynomial, p.val.natDegree=n+3 ∧ counts f=counts p.val.eval := by
  classical
  obtain ⟨q,z,degree,zo,roots,val⟩ := CriticalValueRealization.davis (n+2) (fun i => f (xs i))
    (adjacent_ne order gaps) (alternating_values order gaps turn)
  let p : RealPolynomial := ⟨q,natDegree_pos_iff_degree_pos.mp (by omega)⟩
  have nz : q.derivative≠0 := fun h => by have := natDegree_eq_zero_of_derivative_eq_zero h; omega
  have iffRoot (x : ℝ) : q.derivative.IsRoot x ↔ x∈List.ofFn z := by
    rw [← Polynomial.mem_roots nz,roots]; simp [List.mem_ofFn]
  have zg : OnGaps q.eval (List.ofFn z) := by
    intro a b _ none
    apply CriticalLevels.monotone_branch p
    exact fun w hw hz => none w ((iffRoot w).mp hz) hw
  have nodup : q.derivative.roots.Nodup := by
    rw [roots]; exact (Multiset.nodup_map_iff_of_injective zo.injective).mpr Finset.univ.nodup
  have zt (i) : IsLocalExtr q.eval (z i) := by
    apply simple_critical_turn p nodup
    rw [roots]
    exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have pair (i j : Fin (n+2)) (ij : i.val+1=j.val) :
      (IsLocalMin f (xs i) ↔ IsLocalMin q.eval (z i)) ∧
      (IsLocalMin f (xs j) ↔ IsLocalMin q.eval (z j)) := by
    have lt : i<j := by change i.val<j.val; omega
    have a := endpoint_kinds (order lt) (gap_indices order gaps i j ij)
    have b := endpoint_kinds (zo lt) (gap_indices zo zg i j ij)
    exact ⟨(a.1 (turn i)).trans (by simpa only [val] using (b.1 (zt i)).symm),
      (a.2 (turn j)).trans (by simpa only [val] using (b.2 (zt j)).symm)⟩
  refine ⟨p,degree,matching cont q.continuous tails (divergent_polynomial p) order zo gaps zg turn zt
    (fun i => (val i).symm) ?_ ?_⟩
  · exact (pair 0 ⟨1,by omega⟩ rfl).1
  · exact (pair (Fin.last n).castSucc (Fin.last (n+1)) rfl).2

end
end HiddenDegree.ContinuousTurns
