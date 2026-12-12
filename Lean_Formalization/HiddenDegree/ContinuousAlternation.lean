import HiddenDegree.ContinuousTurns

namespace HiddenDegree.ContinuousTurns
open Set BranchProfile
open scoped Topology
noncomputable section

/-- The signs of the two adjacent monotone branches at a genuine turn
are opposite, including at a horizontal tangent or a nondifferentiable turn. -/
theorem turn_directions {f : ℝ → ℝ} {a b c : ℝ} (ab : a < b) (bc : b < c)
    (left : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b))
    (right : StrictMonoOn f (Icc b c) ∨ StrictAntiOn f (Icc b c)) (extremum : IsLocalExtr f b) :
    (f a < f b ∧ f c < f b) ∨ (f b < f a ∧ f b < f c) := by
  have la : a∈Icc a b := ⟨le_rfl,ab.le⟩
  have lb : b∈Icc a b := ⟨ab.le,le_rfl⟩
  have rb : b∈Icc b c := ⟨le_rfl,bc.le⟩
  have rc : c∈Icc b c := ⟨bc.le,le_rfl⟩
  have nearby (s : Set ℝ) (h : s∈𝓝 b) : ∃ u∈s, ∃ v∈s, u∈Ioo a b ∧ v∈Ioo b c := by
    obtain ⟨l,r,⟨ltb,br⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
    obtain ⟨u,lu,ub⟩ := exists_between (max_lt ab ltb)
    obtain ⟨v,bv,vr⟩ := exists_between (lt_min bc br)
    exact ⟨u,sub ⟨(le_max_right ..).trans_lt lu,ub.trans br⟩,
      v,sub ⟨ltb.trans bv,vr.trans_le (min_le_right ..)⟩,
      ⟨(le_max_left ..).trans_lt lu,ub⟩,⟨bv,vr.trans_le (min_le_left ..)⟩⟩
  rcases extremum with low | high
  · obtain ⟨u,hu,v,hv,au,vc⟩ := nearby {x | f b≤f x} low
    have L := left.resolve_left (fun h => (h ⟨au.1.le,au.2.le⟩ lb au.2).not_ge hu)
    have R := right.resolve_right (fun h => (h rb ⟨vc.1.le,vc.2.le⟩ vc.1).not_ge hv)
    exact Or.inr ⟨L la lb ab,R rb rc bc⟩
  · obtain ⟨u,hu,v,hv,au,vc⟩ := nearby {x | f x≤f b} high
    have L := left.resolve_right (fun h => (h ⟨au.1.le,au.2.le⟩ lb au.2).not_ge hu)
    have R := right.resolve_left (fun h => (h rb ⟨vc.1.le,vc.2.le⟩ vc.1).not_ge hv)
    exact Or.inl ⟨L la lb ab,R rb rc bc⟩

/-- Moving a far endpoint without crossing the level leaves its open-branch
count unchanged. -/
theorem crossing_congr {a a' b b' y : ℝ} (la : a<y ↔ a'<y) (ra : y<a ↔ y<a')
    (lb : b<y ↔ b'<y) (rb : y<b ↔ y<b') : crossing y a b=crossing y a' b' := by
  simp only [crossing,la,ra,lb,rb]

theorem trace_endpoints {a a' b b' y : ℝ} (turns : List ℝ)
    (la : a<y ↔ a'<y) (ra : y<a ↔ y<a') (lb : b<y ↔ b'<y) (rb : y<b ↔ y<b') :
    traceCount y a turns b=traceCount y a' turns b' := by
  induction turns generalizing a a' with
  | nil => exact crossing_congr la ra lb rb
  | cons t ts ih =>
    simp only [traceCount,crossing_congr la ra (Iff.rfl : t<y ↔ t<y) (Iff.rfl : y<t ↔ y<t),
      ih (Iff.rfl : t<y ↔ t<y) (Iff.rfl : y<t ↔ y<t)]

end
end HiddenDegree.ContinuousTurns
