import HiddenDegree.ComputedRows
import HiddenDegree.SuccessiveCaps
import HiddenDegree.RowCertificate
import HiddenDegree.CapTwentyTwo
import HiddenDegree.Cap23Rows0
import HiddenDegree.Cap23Rows5
import HiddenDegree.Cap23Rows10
import HiddenDegree.Cap23Rows15
import HiddenDegree.Cap23Rows20
import HiddenDegree.Cap23Rows25
import HiddenDegree.Cap23Rows30
import HiddenDegree.Cap23Rows35
import HiddenDegree.Cap23Rows40
import HiddenDegree.Cap23Rows45

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem abstract_rows (f : Nat → Nat → Nat)
    (r0 : rowCheck 22 1 23 f 0=true)
    (r1 : rowCheck 22 1 23 f 1=true)
    (r2 : rowCheck 22 1 23 f 2=true)
    (r3 : rowCheck 22 1 23 f 3=true)
    (r4 : rowCheck 22 1 23 f 4=true)
    (r5 : rowCheck 22 1 23 f 5=true)
    (r6 : rowCheck 22 1 23 f 6=true)
    (r7 : rowCheck 22 1 23 f 7=true)
    (r8 : rowCheck 22 1 23 f 8=true)
    (r9 : rowCheck 22 1 23 f 9=true)
    (r10 : rowCheck 22 1 23 f 10=true)
    (r11 : rowCheck 22 1 23 f 11=true)
    (r12 : rowCheck 22 1 23 f 12=true)
    (r13 : rowCheck 22 1 23 f 13=true)
    (r14 : rowCheck 22 1 23 f 14=true)
    (r15 : rowCheck 22 1 23 f 15=true)
    (r16 : rowCheck 22 1 23 f 16=true)
    (r17 : rowCheck 22 1 23 f 17=true)
    (r18 : rowCheck 22 1 23 f 18=true)
    (r19 : rowCheck 22 1 23 f 19=true)
    (r20 : rowCheck 22 1 23 f 20=true)
    (r21 : rowCheck 22 1 23 f 21=true)
    (r22 : rowCheck 22 1 23 f 22=true)
    (r23 : rowCheck 22 1 23 f 23=true)
    (r24 : rowCheck 22 1 23 f 24=true)
    (r25 : rowCheck 22 1 23 f 25=true)
    (r26 : rowCheck 22 1 23 f 26=true)
    (r27 : rowCheck 22 1 23 f 27=true)
    (r28 : rowCheck 22 1 23 f 28=true)
    (r29 : rowCheck 22 1 23 f 29=true)
    (r30 : rowCheck 22 1 23 f 30=true)
    (r31 : rowCheck 22 1 23 f 31=true)
    (r32 : rowCheck 22 1 23 f 32=true)
    (r33 : rowCheck 22 1 23 f 33=true)
    (r34 : rowCheck 22 1 23 f 34=true)
    (r35 : rowCheck 22 1 23 f 35=true)
    (r36 : rowCheck 22 1 23 f 36=true)
    (r37 : rowCheck 22 1 23 f 37=true)
    (r38 : rowCheck 22 1 23 f 38=true)
    (r39 : rowCheck 22 1 23 f 39=true)
    (r40 : rowCheck 22 1 23 f 40=true)
    (r41 : rowCheck 22 1 23 f 41=true)
    (r42 : rowCheck 22 1 23 f 42=true)
    (r43 : rowCheck 22 1 23 f 43=true)
    (r44 : rowCheck 22 1 23 f 44=true)
    (r45 : rowCheck 22 1 23 f 45=true)
    (r46 : rowCheck 22 1 23 f 46=true)
    (r47 : rowCheck 22 1 23 f 47=true) :
    check 22 1 23 47 f=true :=
  add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (first_row r0) r1) r2) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12) r13) r14) r15) r16) r17) r18) r19) r20) r21) r22) r23) r24) r25) r26) r27) r28) r29) r30) r31) r32) r33) r34) r35) r36) r37) r38) r39) r40) r41) r42) r43) r44) r45) r46) r47

private theorem rows : check 22 1 23 47 lookup=true :=
  abstract_rows lookup row_0 row_1 row_2 row_3 row_4 row_5 row_6 row_7 row_8 row_9 row_10 row_11 row_12 row_13 row_14 row_15 row_16 row_17 row_18 row_19 row_20 row_21 row_22 row_23 row_24 row_25 row_26 row_27 row_28 row_29 row_30 row_31 row_32 row_33 row_34 row_35 row_36 row_37 row_38 row_39 row_40 row_41 row_42 row_43 row_44 row_45 row_46 row_47

private theorem stable : closedCheck 22 1 23 closed=true :=
  Cached.certify_closed masks_valid closed (by decide +kernel)
private theorem contained : ((closed 0 ||| lookup 47 0) == lookup 47 0)=true := by decide +kernel
private theorem certificate : upperCheck 22 1 23 47 lookup closed=true :=
  assemble rows stable contained

theorem cap_23 : extremalDegree 23=95 := by
  apply le_antisymm
  · apply from_previous (ε := 1) (b := 47) (by decide) (by decide)
    · have prev := HiddenDegree.Enumeration.Projected.CapTwentyTwo.cap_22
      omega
    · exact upper_sound (d := 22) (by decide) (by decide) (by decide) lookup closed certificate
    · decide
  · apply lower_by_difference (d := 22) (ε := 1) (M := 23) (b := 47)
      (by decide) (by decide) (by decide) (by decide) (by decide) lookup rows
    decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentyThree
