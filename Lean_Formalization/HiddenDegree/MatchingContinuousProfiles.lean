import HiddenDegree.ContinuousBranches

namespace HiddenDegree.ContinuousBranches
open Set BranchProfile
noncomputable section

/-- Count using any enclosing interval beyond a level-dependent radius.
This allows two maps with different abscissae to use common endpoints. -/
theorem profile_beyond {f : ℝ → ℝ} (cont : Continuous f) (tails : DivergentTails f)
    {xs : List ℝ} (ord : xs.Pairwise (·<·)) (gaps : OnGaps f xs) (y : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ a b : ℝ, a ≤ -B → B ≤ b →
      {x | f x=y}.ncard = traceCount y (f a) (xs.map f) (f b) := by
  classical
  obtain ⟨A,tail⟩ := tails (|y|+1)
  obtain ⟨C,bounded⟩ := (xs.map abs).toFinset.finite_toSet.bddAbove
  let B := max 0 (max A C)+1
  have pos : 0<B := by dsimp [B]; linarith [le_max_left 0 (max A C)]
  have hA : A<B := by dsimp [B]; linarith [(le_max_left A C).trans (le_max_right 0 (max A C))]
  have hC : C<B := by dsimp [B]; linarith [(le_max_right A C).trans (le_max_right 0 (max A C))]
  refine ⟨B,pos,?_⟩
  intro a b ha hb
  have inside (x : ℝ) (hx : |x|<B) : x∈Ioo a b := by
    obtain ⟨l,r⟩ := abs_lt.mp hx
    exact ⟨ha.trans_lt l,r.trans_le hb⟩
  have turns (x : ℝ) (hx : x∈xs) := inside x ((bounded (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))).trans_lt hC)
  obtain ⟨X,supp,card⟩ := ordered cont ord (show a < b by linarith) turns (fun c d _ cd _ h => gaps c d cd h) y
  have eq : (X : Set ℝ) = {x | f x=y} := by
    ext x; change x∈X ↔ f x=y; rw [supp]
    refine ⟨And.left,fun hx => ⟨hx,inside x ?_⟩⟩
    by_contra! large
    have h := tail x (hA.le.trans large); rw [hx] at h; linarith
  rw [← eq,Set.ncard_coe_finset,card]

end
end HiddenDegree.ContinuousBranches
