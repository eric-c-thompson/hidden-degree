import HiddenDegree.LadderDistance

namespace HiddenDegree.GridSaturation
open Walk LadderHeights LadderTravel LadderDistance EvenShadow PositiveDefect Filter
noncomputable section

theorem band_length {n H} (C : Centers n H) : 576*H*n ≤ GridBands.length C.v n := by
  have bound (i : Nat) (h : i∈Finset.range n) : 576*H ≤ Walk.distance (C.v i) (C.v (i+1)) := by
    have hi := Finset.mem_range.mp h
    have := C.bands i (by omega)
    have := C.bands (i+1) hi
    unfold Walk.distance; omega
  simpa [GridBands.length,mul_comm n] using Finset.sum_le_sum bound

/-- Relative loss is at most 1/H, uniformly for every nontrivial ladder. -/
theorem relative_loss {n H} (C : Centers n H) (hn : 0 < n) :
    let d : ℝ := defect (realizable C) (center_reached C (Nat.le_refl n))
    let den : ℝ := (C.v n:ℝ)+(GridBands.length C.v n:ℝ)
    0 < den ∧ 0 ≤ 1-d/den ∧ 1-d/den ≤ 1/(H:ℝ) := by
  have pair := defect_bounds C hn
  dsimp only at pair ⊢
  have low : (C.v n:ℝ)+(GridBands.length C.v n:ℝ)-48*(n:ℝ)-8 ≤
      ((defect (realizable C) (center_reached C (Nat.le_refl n)):ℤ):ℝ) := by exact_mod_cast pair.1
  have high : ((defect (realizable C) (center_reached C (Nat.le_refl n)):ℤ):ℝ) ≤
      (C.v n:ℝ)+(GridBands.length C.v n:ℝ) := by exact_mod_cast pair.2
  have travel : 576*(H:ℝ)*(n:ℝ) ≤ (GridBands.length C.v n:ℝ) := by exact_mod_cast band_length C
  have hr : (0:ℝ) < H := by exact_mod_cast C.positive
  have nr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have pos : 0 < (C.v n:ℝ)+(GridBands.length C.v n:ℝ) := by nlinarith [mul_pos hr (show (0:ℝ) < n by linarith)]
  refine ⟨pos,sub_nonneg.mpr ((div_le_one pos).mpr high),?_⟩
  rw [sub_div' pos.ne',one_mul,div_le_div_iff₀ pos hr]
  nlinarith [mul_le_mul_of_nonneg_right (show (C.v n:ℝ)+GridBands.length C.v n-
    (defect (realizable C) (center_reached C (Nat.le_refl n)):ℝ) ≤ 56*(n:ℝ) by linarith) hr.le,
    mul_nonneg hr.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- A one-dimensional grid with increasing side length is sufficient for
the saturation assertion; the near-quadratic cap bound uses growing dimension. -/
def family (t : Nat) : Centers (t+1) (GridEncoding.height 1 (t+2)) := by
  simpa using grid 1 (t+2) (by omega)

def u (t : Nat) := (family t).v (t+1)
def dist (t : Nat) := originalDistance (realizable (family t)) (center_reached (family t) (Nat.le_refl _))
def delta (t : Nat) := defect (realizable (family t)) (center_reached (family t) (Nat.le_refl _))
def cap (t : Nat) := 1408*GridEncoding.height 1 (t+2)+10

theorem cap_valid (t s : Nat) (hs : s∈augmentedSpectrum (labels (family t).v (t+1)) (u t)) : s ≤ cap t :=
  LadderTravel.cap (family t) hs

private theorem height_ge (t : Nat) : t+2 ≤ GridEncoding.height 1 (t+2) := by
  simp [GridEncoding.height]; nlinarith

theorem saturation : Tendsto (fun t : Nat => (delta t:ℝ)/((u t:ℝ)+(dist t:ℝ))) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,hk⟩ := exists_nat_gt (1/ε)
  have hk' := (div_lt_iff₀ he).mp hk
  filter_upwards [eventually_ge_atTop K] with t ht
  have p := relative_loss (family t) (Nat.succ_pos t)
  have h : K ≤ GridEncoding.height 1 (t+2) := (ht.trans (by omega : t ≤ t+2)).trans (height_ge t)
  have hr : (0:ℝ) < GridEncoding.height 1 (t+2) := by exact_mod_cast (family t).positive
  have kr : (K:ℝ) ≤ GridEncoding.height 1 (t+2) := by exact_mod_cast h
  change _ ∧ 0 ≤ 1-(delta t:ℝ)/((u t:ℝ)+_) ∧ _ at p
  rw [Real.dist_eq,abs_sub_comm]
  unfold dist; rw [exact_distance]
  rw [abs_of_nonneg p.2.1]
  apply p.2.2.trans_lt ((div_lt_iff₀ hr).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_right kr he.le]

theorem distance_growth : Tendsto (fun t : Nat => (dist t:ℝ)/(cap t:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨K,hk⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop (4*K)] with t ht
  apply hk.trans
  have size : (1:ℝ) ≤ GridEncoding.height 1 (t+2) := by
    exact_mod_cast (show 1 ≤ GridEncoding.height 1 (t+2) from (family t).positive)
  have step : 4*(K:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  have weight := band_length (family t)
  have realWeight : 576*(GridEncoding.height 1 (t+2):ℝ)*((t:ℝ)+1) ≤ (dist t:ℝ) := by
    unfold dist; rw [exact_distance]; exact_mod_cast weight
  have capPos : (0:ℝ) < cap t := by unfold cap; positivity
  apply (le_div_iff₀ capPos).mpr
  unfold cap; push_cast
  nlinarith [mul_le_mul_of_nonneg_right step (Nat.cast_nonneg (GridEncoding.height 1 (t+2)) : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_right size (Nat.cast_nonneg K : (0:ℝ) ≤ K)]

end
end HiddenDegree.GridSaturation
