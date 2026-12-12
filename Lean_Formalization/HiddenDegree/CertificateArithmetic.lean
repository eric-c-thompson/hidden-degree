import HiddenDegree.LadderSixRows
import HiddenDegree.RootedPrefixCensus
import HiddenDegree.GridSaturation
import Batteries.Tactic.OpenPrivate

/-! Integer arithmetic of the supplementary ladder and rooted-prefix checks. -/
namespace HiddenDegree.CertificateArithmetic
open Walk LadderHeights LadderTour LadderDistance RootedPaths
open private length_join from HiddenDegree.LadderTour

/-- Subtract the degree of the specified odd tour and the unit parity offset
from the two-phase even lower bound, exactly as in the certificate. -/
def computedLower (v : Nat → Nat) (n : Nat) : ℤ :=
  let L : ℤ := GridBands.length v n
  let oddCost : ℤ := Walk.length 0 (outward v n ++ back v n)
  2 + (v n : ℤ) + L + 2 * (L - 8 * (n : ℤ)) - (1 + oddCost) - 1

theorem tour_certificate {n H} (C : Centers n H) :
    OddAdmissible (outward C.v n ++ back C.v n) ∧
    (∀ a, a ∈ emissions 0 0 (outward C.v n ++ back C.v n) ↔ a ∈ labels C.v n) ∧
    Walk.length 0 (outward C.v n ++ back C.v n) = 2 * GridBands.length C.v n + 8 := by
  refine ⟨by simp [OddAdmissible, endpoint_append, last_out, last_back], ?_, ?_⟩
  · intro a
    rw [mem_emissions_append, last_out, outward_cover C (Nat.le_refl n)]
    exact ⟨fun h => h.elim id (back_valid C (Nat.le_refl n) a), Or.inl⟩
  · rw [length_join, last_out]
    exact LadderCertificateBounds.tour_exact C (Nat.le_refl n)

theorem computed_formula {n H} (C : Centers n H) :
    computedLower C.v n =
      (C.v n : ℤ) + GridBands.length C.v n - 16 * (n : ℤ) - 8 := by
  unfold computedLower
  rw [(tour_certificate C).2.2]
  dsimp only
  omega

theorem certificate_bounds {n H} (C : Centers n H) (hn : 0 < n) :
    0 < (C.v n : ℤ) + GridBands.length C.v n - 48 * (n : ℤ) - 8 ∧
    (C.v n : ℤ) + GridBands.length C.v n - 48 * (n : ℤ) - 8 ≤ computedLower C.v n ∧
    computedLower C.v n ≤
      PositiveDefect.defect (realizable C) (center_reached C (Nat.le_refl n)) := by
  have travel := GridSaturation.band_length C
  have low : 576 * n ≤ GridBands.length C.v n :=
    (Nat.mul_le_mul_right n (show 576 ≤ 576 * H by have := C.positive; omega)).trans travel
  rw [computed_formula C]
  exact ⟨by omega, by omega, LadderCertificateBounds.defect_lower C hn⟩

/-- The certificate value itself suffices for every allowed nontrivial
prefix, including paths with repeated consecutive-pair sums. -/
theorem prefix_bound {R n} (s : Sequence R n) (hn : 0 < n) :
    (∀ a ∈ EvenShadow.augmentedSpectrum (labels (centers s).v n) ((centers s).v n),
      a ≤ 1408 * (R + 1) + 10) ∧
    (R : ℤ) * n ≤ computedLower (centers s).v n ∧
    computedLower (centers s).v n ≤ PositiveDefect.defect (realizable (centers s))
      (center_reached (centers s) (Nat.le_refl n)) := by
  let C := centers s
  refine ⟨(RootedPrefixCensus.transfer s hn).1, ?_, (certificate_bounds C hn).2.2⟩
  have bound : 576 * ((R : ℤ) + 1) * (n : ℤ) ≤ (GridBands.length C.v n : ℤ) := by
    exact_mod_cast GridSaturation.band_length C
  have pos : (1 : ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  change (R : ℤ) * n ≤ computedLower C.v n
  rw [computed_formula C]
  nlinarith [mul_nonneg (Int.natCast_nonneg R) (Int.natCast_nonneg n), Int.natCast_nonneg (C.v n)]

def gridLower (d m : Nat) (hm : 2 ≤ m) := computedLower (grid d m hm).v (m^d - 1)

private theorem check_row {d m size cap travel lower : Nat} {hm : 2 ≤ m}
    (row : LadderSixRows.Row d m hm size cap travel lower)
    (last : ((grid d m hm).v (m^d-1) : ℤ) + travel - 16 * ((m^d-1 : Nat) : ℤ) - 8 = lower) :
    gridLower d m hm = lower := by
  unfold gridLower
  rw [computed_formula (grid d m hm), row.2.2.1]
  exact last

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem six_computed_values :
    gridLower 1 2 (by decide) = 26216 ∧
    gridLower 1 3 (by decide) = 77656 ∧
    gridLower 2 2 (by decide) = 368584 ∧
    gridLower 2 4 (by decide) = 21626632 ∧
    gridLower 3 3 (by decide) = 100726744 ∧
    gridLower 3 8 (by decide) = 259040206856 := by
  exact ⟨check_row LadderSixRows.grid_1_2 (by decide +kernel),
    check_row LadderSixRows.grid_1_3 (by decide +kernel),
    check_row LadderSixRows.grid_2_2 (by decide +kernel),
    check_row LadderSixRows.grid_2_4 (by decide +kernel),
    check_row LadderSixRows.grid_3_3 (by decide +kernel),
    check_row LadderSixRows.grid_3_8 (by decide +kernel)⟩

end HiddenDegree.CertificateArithmetic
