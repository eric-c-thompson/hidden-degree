import HiddenDegree.ExactMaximum
import HiddenDegree.SmallCaps
import HiddenDegree.CapsNineToTwelve
import HiddenDegree.CapsThirteenToSixteen
import HiddenDegree.CapsSeventeenToEighteen
import Batteries.Tactic.OpenPrivate

namespace HiddenDegree.Enumeration.Projected.Census
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem row_1 : CsvRow 1 1 0 0 0 1 := by
  apply csv_odd (by decide) (by decide) Packed.SmallCaps.cap_1
  · change extremalDegree 0<1
    rw [PolynomialFibers.extremalDegree_zero]
    decide

open private c2p0 c2p0Closed c2p0Cert from HiddenDegree.SmallCaps in
theorem row_2 : CsvRow 2 0 2 0 0 2 := by
  have cert := packed_selection (M := 2) (d := 3) (b := 1) (by decide) (by decide)
    c2p0 c2p0Closed c2p0Cert
  apply csv_even (by decide) (by decide) Packed.SmallCaps.cap_2
  · change extremalDegree 1<2
    rw [Packed.SmallCaps.cap_1]
    decide

  · have zero : (missingOne 2).card=0 := by
      rw [selection_card cert]
      decide +kernel
    rw [Finset.card_eq_zero.mp zero]
    exact empty_class
  · rw [selection_card cert]
    decide +kernel

theorem row_3 : CsvRow 3 3 0 0 0 3 := by
  apply csv_odd (by decide) (by decide) Packed.SmallCaps.cap_3
  · change extremalDegree 2<3
    rw [Packed.SmallCaps.cap_2]
    decide

open private c4p0 c4p0Closed c4p0Cert from HiddenDegree.SmallCaps in
theorem row_4 : CsvRow 4 0 4 4 1 4 := by
  have cert := packed_selection (M := 4) (d := 5) (b := 2) (by decide) (by decide)
    c4p0 c4p0Closed c4p0Cert
  apply csv_even (by decide) (by decide) Packed.SmallCaps.cap_4
  · change extremalDegree 3<4
    rw [Packed.SmallCaps.cap_3]
    decide
  · apply selection_maximum (k := 2) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

theorem row_5 : CsvRow 5 7 0 0 0 7 := by
  apply csv_odd (by decide) (by decide) Packed.SmallCaps.cap_5
  · change extremalDegree 4<7
    rw [Packed.SmallCaps.cap_4]
    decide

open private c6p0 c6p0Closed c6p0Cert from HiddenDegree.SmallCaps in
theorem row_6 : CsvRow 6 0 8 6 3 8 := by
  have cert := packed_selection (M := 6) (d := 7) (b := 4) (by decide) (by decide)
    c6p0 c6p0Closed c6p0Cert
  apply csv_even (by decide) (by decide) Packed.SmallCaps.cap_6
  · change extremalDegree 5<8
    rw [Packed.SmallCaps.cap_5]
    decide
  · apply selection_maximum (k := 3) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

theorem row_7 : CsvRow 7 9 0 0 0 9 := by
  apply csv_odd (by decide) (by decide) Packed.SmallCaps.cap_7
  · change extremalDegree 6<9
    rw [Packed.SmallCaps.cap_6]
    decide

open private c8p0 c8p0Closed c8p0Cert from HiddenDegree.SmallCaps in
theorem row_8 : CsvRow 8 0 10 10 10 10 := by
  have cert := packed_selection (M := 8) (d := 9) (b := 5) (by decide) (by decide)
    c8p0 c8p0Closed c8p0Cert
  apply csv_even (by decide) (by decide) Packed.SmallCaps.cap_8
  · change extremalDegree 7<10
    rw [Packed.SmallCaps.cap_7]
    decide
  · apply selection_maximum (k := 5) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

theorem row_9 : CsvRow 9 15 0 0 0 15 := by
  apply csv_odd (by decide) (by decide) Packed.CapsNineToTwelve.cap_9
  · change extremalDegree 8<15
    rw [Packed.SmallCaps.cap_8]
    decide

open private c10p0 c10p0Closed c10p0Cert from HiddenDegree.CapsNineToTwelve in
theorem row_10 : CsvRow 10 0 16 16 44 16 := by
  have cert := packed_selection (M := 10) (d := 11) (b := 8) (by decide) (by decide)
    c10p0 c10p0Closed c10p0Cert
  apply csv_even (by decide) (by decide) Packed.CapsNineToTwelve.cap_10
  · change extremalDegree 9<16
    rw [Packed.CapsNineToTwelve.cap_9]
    decide
  · apply selection_maximum (k := 8) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

theorem row_11 : CsvRow 11 25 0 0 0 25 := by
  apply csv_odd (by decide) (by decide) Packed.CapsNineToTwelve.cap_11
  · change extremalDegree 10<25
    rw [Packed.CapsNineToTwelve.cap_10]
    decide

open private c12p0 c12p0Closed c12p0Cert from HiddenDegree.CapsNineToTwelve in
theorem row_12 : CsvRow 12 0 26 26 188 26 := by
  have cert := packed_selection (M := 12) (d := 13) (b := 13) (by decide) (by decide)
    c12p0 c12p0Closed c12p0Cert
  apply csv_even (by decide) (by decide) Packed.CapsNineToTwelve.cap_12
  · change extremalDegree 11<26
    rw [Packed.CapsNineToTwelve.cap_11]
    decide
  · apply selection_maximum (k := 13) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

theorem row_13 : CsvRow 13 37 0 0 0 37 := by
  apply csv_odd (by decide) (by decide) CapsThirteenToSixteen.cap_13
  · change extremalDegree 12<37
    rw [Packed.CapsNineToTwelve.cap_12]
    decide

open private c14p0 c14p0Closed c14p0Cert from HiddenDegree.CapsThirteenToSixteen in
theorem row_14 : CsvRow 14 0 38 30 740 38 := by
  have cert := projected_selection (M := 14) (d := 13) (b := 19) (by decide) (by decide)
    c14p0 c14p0Closed c14p0Cert
  apply csv_even (by decide) (by decide) CapsThirteenToSixteen.cap_14
  · change extremalDegree 13<38
    rw [CapsThirteenToSixteen.cap_13]
    decide
  · apply selection_maximum (k := 15) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

theorem row_15 : CsvRow 15 43 0 0 0 43 := by
  apply csv_odd (by decide) (by decide) CapsThirteenToSixteen.cap_15
  · change extremalDegree 14<43
    rw [CapsThirteenToSixteen.cap_14]
    decide

open private c16p0 c16p0Closed c16p0Cert from HiddenDegree.CapsThirteenToSixteen in
theorem row_16 : CsvRow 16 0 44 44 2931 44 := by
  have cert := projected_selection (M := 16) (d := 15) (b := 22) (by decide) (by decide)
    c16p0 c16p0Closed c16p0Cert
  apply csv_even (by decide) (by decide) CapsThirteenToSixteen.cap_16
  · change extremalDegree 15<44
    rw [CapsThirteenToSixteen.cap_15]
    decide
  · apply selection_maximum (k := 22) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

theorem row_17 : CsvRow 17 55 0 0 0 55 := by
  apply csv_odd (by decide) (by decide) CapsSeventeenToEighteen.cap_17
  · change extremalDegree 16<55
    rw [CapsThirteenToSixteen.cap_16]
    decide

open private c18p0 c18p0Closed c18p0Cert from HiddenDegree.CapsSeventeenToEighteen in
theorem row_18 : CsvRow 18 0 56 52 11597 56 := by
  have cert := projected_selection (M := 18) (d := 17) (b := 28) (by decide) (by decide)
    c18p0 c18p0Closed c18p0Cert
  apply csv_even (by decide) (by decide) CapsSeventeenToEighteen.cap_18
  · change extremalDegree 17<56
    rw [CapsSeventeenToEighteen.cap_17]
    decide
  · apply selection_maximum (k := 26) cert (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  · rw [selection_card cert]
    decide +kernel

end HiddenDegree.Enumeration.Projected.Census
