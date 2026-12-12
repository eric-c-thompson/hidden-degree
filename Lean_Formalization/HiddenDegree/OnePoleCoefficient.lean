import HiddenDegree.OddLeafDegree

/-! The one-pole witnesses in Appendix A give an elementary lower bound at
every sufficiently large inclusive cap. -/
namespace HiddenDegree.LeafColumns
open PolynomialFibers PolynomialBounds Filter
noncomputable section

theorem spectrum_greatest {k : ℕ} (hk : 0 < k) :
    IsGreatest (↑(spectrumAt k) : Set ℕ) (4*k-1) := by
  constructor
  · change 4*k-1 ∈ ((labelsAt k).map (1 + ·)).toFinset
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨4*k-2, (label_iff ..).mpr (Or.inr (Or.inr ?_)), by omega⟩
    omega
  · intro a ha
    change a ∈ ((labelsAt k).map (1 + ·)).toFinset at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rcases (label_iff ..).mp hb with h | h | h <;> omega

theorem one_pole_bounds (k : ℕ) : k^2 ≤ F k ∧ F k ≤ k^2+2*k+2 := by
  rw [formula, show (k+1)^2=k^2+2*k+1 by ring]
  split_ifs <;> omega

theorem degree_at_cap {M : ℕ} (hM : 4 ≤ M) :
    ((M+1)/4)^2 ≤ extremalDegree M := by
  let k := (M+1)/4
  have hk : 0<k := by dsimp [k]; omega
  apply (one_pole_bounds k).1.trans
  apply minimumDegree_le_extremalDegree (feasible k)
  intro a ha
  have cap := (spectrum_greatest hk).2 ha
  apply Finset.mem_range.mpr
  dsimp [k] at cap
  omega

/-- This lower coefficient uses only the one-pole family. The bound applies
to all inclusive caps beyond one threshold for each positive tolerance. -/
theorem one_pole_eventual_lower (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, (1/16 : ℝ)-ε < (extremalDegree M : ℝ)/(M:ℝ)^2 := by
  have inv : Tendsto (fun M : ℕ => (M:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have limit := (((tendsto_const_nhds (x := (1:ℝ))).sub (inv.const_mul 2)).pow 2).div_const 16
  have val : (1-2*(0:ℝ))^2/16=1/16 := by norm_num
  rw [val] at limit
  have low : ∀ᶠ M : ℕ in atTop, (1/16:ℝ)-ε < (1-2*(M:ℝ)⁻¹)^2/16 :=
    limit (Ioi_mem_nhds (by linarith : (1/16:ℝ)-ε<1/16))
  filter_upwards [eventually_ge_atTop 4, low] with M hM h
  apply h.trans_le
  change (1-2*(M:ℝ)⁻¹)^2/16 ≤ _
  have pos : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  let k := (M+1)/4
  have cap : M ≤ 4*k+2 := by dsimp [k]; omega
  have cr : (M:ℝ) ≤ 4*(k:ℝ)+2 := by exact_mod_cast cap
  have m4 : (4:ℝ) ≤ M := by exact_mod_cast hM
  have sq := pow_le_pow_left₀ (by linarith : (0:ℝ)≤M-2) (by linarith : (M:ℝ)-2≤4*k) 2
  have degree : (k:ℝ)^2 ≤ extremalDegree M := by exact_mod_cast degree_at_cap hM
  field_simp [ne_of_gt pos]
  nlinarith

end
end HiddenDegree.LeafColumns
