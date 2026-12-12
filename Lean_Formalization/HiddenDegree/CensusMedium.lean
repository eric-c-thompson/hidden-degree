import HiddenDegree.CensusSmall
import HiddenDegree.CapNineteenCompact
import HiddenDegree.CapTwenty
import HiddenDegree.CapTwentyOne
import HiddenDegree.CapTwentyTwo
import HiddenDegree.CapTwentyThree
import HiddenDegree.CapTwentyFour
import Batteries.Tactic.OpenPrivate

namespace HiddenDegree.Enumeration.Projected.Census
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem row_19 : CsvRow 19 69 0 0 0 69 := by
  apply csv_odd (by decide) (by decide) CapNineteenCompact.cap_19
  · change extremalDegree 18<69
    rw [CapsSeventeenToEighteen.cap_18]
    decide

open private lookup closed certificate from HiddenDegree.CapTwenty in
theorem row_20 : CsvRow 20 0 70 62 45272 70 := by
  have cert := projected_selection (M := 20) (d := 19) (b := 35) (by decide) (by decide)
    lookup closed certificate
  apply csv_even (by decide) (by decide) CapTwenty.cap_20
  · change extremalDegree 19<70
    rw [CapNineteenCompact.cap_19]
    decide
  · apply selection_maximum (k := 31) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

theorem row_21 : CsvRow 21 77 0 0 0 77 := by
  apply csv_odd (by decide) (by decide) CapTwentyOne.cap_21
  · change extremalDegree 20<77
    rw [CapTwenty.cap_20]
    decide

open private certificate from HiddenDegree.CapTwentyTwo in
theorem row_22 : CsvRow 22 0 78 74 179583 78 := by
  have cert := projected_selection (M := 22) (d := 21) (b := 39) (by decide) (by decide)
    CapTwentyTwo.lookup CapTwentyTwo.closed certificate
  apply csv_even (by decide) (by decide) CapTwentyTwo.cap_22
  · change extremalDegree 21<78
    rw [CapTwentyOne.cap_21]
    decide
  · apply selection_maximum (k := 37) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

theorem row_23 : CsvRow 23 95 0 0 0 95 := by
  apply csv_odd (by decide) (by decide) CapTwentyThree.cap_23
  · change extremalDegree 22<95
    rw [CapTwentyTwo.cap_22]
    decide

open private certificate from HiddenDegree.CapTwentyFour in
theorem row_24 : CsvRow 24 0 96 90 704211 96 := by
  have cert := projected_selection (M := 24) (d := 23) (b := 48) (by decide) (by decide)
    CapTwentyFour.lookup CapTwentyFour.closed certificate
  apply csv_even (by decide) (by decide) CapTwentyFour.cap_24
  · change extremalDegree 23<96
    rw [CapTwentyThree.cap_23]
    decide
  · apply selection_maximum (k := 45) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

end HiddenDegree.Enumeration.Projected.Census
