import HiddenDegree.SmallCaps
import HiddenDegree.CapsNineToTwelve
import HiddenDegree.CapsThirteenToSixteen
import HiddenDegree.CapsSeventeenToEighteen
import HiddenDegree.CapTwentySixCounts
import HiddenDegree.CapTwentySix
import HiddenDegree.PolynomialConsequences
import Mathlib.Tactic.IntervalCases

namespace HiddenDegree.Enumeration
open PolynomialFibers PolynomialConsequences ExtremalWitnesses

theorem parity_before_failure {r : Nat} (lo : 1≤r) (hi : r≤12) :
    extremalDegree (2*r)=extremalDegree (2*r-1)+1 := by
  interval_cases r
  · change extremalDegree 2=extremalDegree 1+1
    rw [Packed.SmallCaps.cap_2,Packed.SmallCaps.cap_1]
  · change extremalDegree 4=extremalDegree 3+1
    rw [Packed.SmallCaps.cap_4,Packed.SmallCaps.cap_3]
  · change extremalDegree 6=extremalDegree 5+1
    rw [Packed.SmallCaps.cap_6,Packed.SmallCaps.cap_5]
  · change extremalDegree 8=extremalDegree 7+1
    rw [Packed.SmallCaps.cap_8,Packed.SmallCaps.cap_7]
  · change extremalDegree 10=extremalDegree 9+1
    rw [Packed.CapsNineToTwelve.cap_10,Packed.CapsNineToTwelve.cap_9]
  · change extremalDegree 12=extremalDegree 11+1
    rw [Packed.CapsNineToTwelve.cap_12,Packed.CapsNineToTwelve.cap_11]
  · change extremalDegree 14=extremalDegree 13+1
    rw [Projected.CapsThirteenToSixteen.cap_14,Projected.CapsThirteenToSixteen.cap_13]
  · change extremalDegree 16=extremalDegree 15+1
    rw [Projected.CapsThirteenToSixteen.cap_16,Projected.CapsThirteenToSixteen.cap_15]
  · change extremalDegree 18=extremalDegree 17+1
    rw [Projected.CapsSeventeenToEighteen.cap_18,Projected.CapsSeventeenToEighteen.cap_17]
  · change extremalDegree 20=extremalDegree 19+1
    rw [Projected.CapTwenty.cap_20,Projected.CapNineteenCompact.cap_19]
  · change extremalDegree 22=extremalDegree 21+1
    rw [Projected.CapTwentyTwo.cap_22,Projected.CapTwentyOne.cap_21]
  · change extremalDegree 24=extremalDegree 23+1
    rw [Projected.CapTwentyFour.cap_24,Projected.CapTwentyThree.cap_23]

theorem failure_at_thirteen : extremalDegree (2*13)≠extremalDegree (2*13-1)+1 := by
  change extremalDegree 26≠extremalDegree 25+1
  rw [Projected.CapTwentySix.cap_26,Projected.CapTwentyFive.cap_25]
  decide

theorem even_extremizer :
    evenCounts.toFinset∈cappedSpectra 26 ∧
      ∃ h : Realizable evenCounts.toFinset, minimumDegree _ h=extremalDegree 26 := by
  obtain ⟨h,degree⟩ := fixed_witness_degrees.2
  refine ⟨(mem_cappedSpectra ..).mpr ⟨?_,h⟩,h,degree.trans Projected.CapTwentySix.cap_26.symm⟩
  intro a ha
  simp [evenCounts] at ha
  apply Finset.mem_range.mpr
  omega

/-- Section 5, Theorem 5.1, with the actual even extremizer and the two
parity-specific counts of distinct realizable polynomial spectra. -/
theorem first_failure :
    (∀ r : Nat, 1≤r → r≤12 → extremalDegree (2*r)=extremalDegree (2*r-1)+1) ∧
    extremalDegree 26≠extremalDegree 25+1 ∧
    extremalDegree 25=103 ∧ extremalDegree 26=108 ∧
    (evenCounts.toFinset∈cappedSpectra 26 ∧
      ∃ h : Realizable evenCounts.toFinset, minimumDegree _ h=extremalDegree 26) ∧
    (Projected.paritySpectra 1 25).card=2752570 ∧
    (Projected.paritySpectra 0 26).card=6460652 :=
  ⟨fun _ a b => parity_before_failure a b,failure_at_thirteen,
    Projected.CapTwentyFive.cap_25,Projected.CapTwentySix.cap_26,even_extremizer,
    Projected.CapTwentyFive.spectrum_count,Projected.CapTwentySix.spectrum_count⟩

end HiddenDegree.Enumeration
