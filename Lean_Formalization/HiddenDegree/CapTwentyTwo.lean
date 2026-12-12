import HiddenDegree.ComputedRows
import HiddenDegree.SuccessiveCaps
import HiddenDegree.RowCertificate
import HiddenDegree.CapTwentyOne
import HiddenDegree.Cap22Rows0
import HiddenDegree.Cap22Rows6
import HiddenDegree.Cap22Rows12
import HiddenDegree.Cap22Rows18
import HiddenDegree.Cap22Rows24
import HiddenDegree.Cap22Rows30
import HiddenDegree.Cap22Rows36

namespace HiddenDegree.Enumeration.Projected.CapTwentyTwo
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem abstract_rows (f : Nat → Nat → Nat)
    (r0 : rowCheck 21 0 22 f 0=true)
    (r1 : rowCheck 21 0 22 f 1=true)
    (r2 : rowCheck 21 0 22 f 2=true)
    (r3 : rowCheck 21 0 22 f 3=true)
    (r4 : rowCheck 21 0 22 f 4=true)
    (r5 : rowCheck 21 0 22 f 5=true)
    (r6 : rowCheck 21 0 22 f 6=true)
    (r7 : rowCheck 21 0 22 f 7=true)
    (r8 : rowCheck 21 0 22 f 8=true)
    (r9 : rowCheck 21 0 22 f 9=true)
    (r10 : rowCheck 21 0 22 f 10=true)
    (r11 : rowCheck 21 0 22 f 11=true)
    (r12 : rowCheck 21 0 22 f 12=true)
    (r13 : rowCheck 21 0 22 f 13=true)
    (r14 : rowCheck 21 0 22 f 14=true)
    (r15 : rowCheck 21 0 22 f 15=true)
    (r16 : rowCheck 21 0 22 f 16=true)
    (r17 : rowCheck 21 0 22 f 17=true)
    (r18 : rowCheck 21 0 22 f 18=true)
    (r19 : rowCheck 21 0 22 f 19=true)
    (r20 : rowCheck 21 0 22 f 20=true)
    (r21 : rowCheck 21 0 22 f 21=true)
    (r22 : rowCheck 21 0 22 f 22=true)
    (r23 : rowCheck 21 0 22 f 23=true)
    (r24 : rowCheck 21 0 22 f 24=true)
    (r25 : rowCheck 21 0 22 f 25=true)
    (r26 : rowCheck 21 0 22 f 26=true)
    (r27 : rowCheck 21 0 22 f 27=true)
    (r28 : rowCheck 21 0 22 f 28=true)
    (r29 : rowCheck 21 0 22 f 29=true)
    (r30 : rowCheck 21 0 22 f 30=true)
    (r31 : rowCheck 21 0 22 f 31=true)
    (r32 : rowCheck 21 0 22 f 32=true)
    (r33 : rowCheck 21 0 22 f 33=true)
    (r34 : rowCheck 21 0 22 f 34=true)
    (r35 : rowCheck 21 0 22 f 35=true)
    (r36 : rowCheck 21 0 22 f 36=true)
    (r37 : rowCheck 21 0 22 f 37=true)
    (r38 : rowCheck 21 0 22 f 38=true)
    (r39 : rowCheck 21 0 22 f 39=true) :
    check 21 0 22 39 f=true :=
  add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (first_row r0) r1) r2) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12) r13) r14) r15) r16) r17) r18) r19) r20) r21) r22) r23) r24) r25) r26) r27) r28) r29) r30) r31) r32) r33) r34) r35) r36) r37) r38) r39

private theorem rows : check 21 0 22 39 lookup=true :=
  abstract_rows lookup row_0 row_1 row_2 row_3 row_4 row_5 row_6 row_7 row_8 row_9 row_10 row_11 row_12 row_13 row_14 row_15 row_16 row_17 row_18 row_19 row_20 row_21 row_22 row_23 row_24 row_25 row_26 row_27 row_28 row_29 row_30 row_31 row_32 row_33 row_34 row_35 row_36 row_37 row_38 row_39

private theorem stable : closedCheck 21 0 22 closed=true :=
  Cached.certify_closed masks_valid closed (by decide +kernel)
private theorem contained : ((closed 1 ||| lookup 39 1) == lookup 39 1)=true := by decide +kernel
private theorem certificate : upperCheck 21 0 22 39 lookup closed=true :=
  assemble rows stable contained

theorem cap_22 : extremalDegree 22=78 := by
  apply le_antisymm
  · apply from_previous (ε := 0) (b := 39) (by decide) (by decide)
    · have prev := HiddenDegree.Enumeration.Projected.CapTwentyOne.cap_21
      omega
    · exact upper_sound (d := 21) (by decide) (by decide) (by decide) lookup closed certificate
    · decide
  · apply lower_by_difference (d := 21) (ε := 0) (M := 22) (b := 39)
      (by decide) (by decide) (by decide) (by decide) (by decide) lookup rows
    decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentyTwo
