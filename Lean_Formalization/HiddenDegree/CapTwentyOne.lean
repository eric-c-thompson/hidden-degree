import HiddenDegree.SuccessiveCaps
import HiddenDegree.CapTwenty
import HiddenDegree.Cap21Rows0
import HiddenDegree.Cap21Rows6
import HiddenDegree.Cap21Rows12
import HiddenDegree.Cap21Rows18
import HiddenDegree.Cap21Rows24
import HiddenDegree.Cap21Rows30
import HiddenDegree.Cap21Rows36

namespace HiddenDegree.Enumeration.Projected.CapTwentyOne
open PolynomialFibers
open Packed (Has)

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem chain (f : Nat → Nat → Nat)
    (r0 : rowCheck 20 1 21 f 0=true)
    (r1 : rowCheck 20 1 21 f 1=true)
    (r2 : rowCheck 20 1 21 f 2=true)
    (r3 : rowCheck 20 1 21 f 3=true)
    (r4 : rowCheck 20 1 21 f 4=true)
    (r5 : rowCheck 20 1 21 f 5=true)
    (r6 : rowCheck 20 1 21 f 6=true)
    (r7 : rowCheck 20 1 21 f 7=true)
    (r8 : rowCheck 20 1 21 f 8=true)
    (r9 : rowCheck 20 1 21 f 9=true)
    (r10 : rowCheck 20 1 21 f 10=true)
    (r11 : rowCheck 20 1 21 f 11=true)
    (r12 : rowCheck 20 1 21 f 12=true)
    (r13 : rowCheck 20 1 21 f 13=true)
    (r14 : rowCheck 20 1 21 f 14=true)
    (r15 : rowCheck 20 1 21 f 15=true)
    (r16 : rowCheck 20 1 21 f 16=true)
    (r17 : rowCheck 20 1 21 f 17=true)
    (r18 : rowCheck 20 1 21 f 18=true)
    (r19 : rowCheck 20 1 21 f 19=true)
    (r20 : rowCheck 20 1 21 f 20=true)
    (r21 : rowCheck 20 1 21 f 21=true)
    (r22 : rowCheck 20 1 21 f 22=true)
    (r23 : rowCheck 20 1 21 f 23=true)
    (r24 : rowCheck 20 1 21 f 24=true)
    (r25 : rowCheck 20 1 21 f 25=true)
    (r26 : rowCheck 20 1 21 f 26=true)
    (r27 : rowCheck 20 1 21 f 27=true)
    (r28 : rowCheck 20 1 21 f 28=true)
    (r29 : rowCheck 20 1 21 f 29=true)
    (r30 : rowCheck 20 1 21 f 30=true)
    (r31 : rowCheck 20 1 21 f 31=true)
    (r32 : rowCheck 20 1 21 f 32=true)
    (r33 : rowCheck 20 1 21 f 33=true)
    (r34 : rowCheck 20 1 21 f 34=true)
    (r35 : rowCheck 20 1 21 f 35=true)
    (r36 : rowCheck 20 1 21 f 36=true)
    (r37 : rowCheck 20 1 21 f 37=true)
    (r38 : rowCheck 20 1 21 f 38=true) :
    check 20 1 21 38 f=true :=
  add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (first_row r0) r1) r2) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12) r13) r14) r15) r16) r17) r18) r19) r20) r21) r22) r23) r24) r25) r26) r27) r28) r29) r30) r31) r32) r33) r34) r35) r36) r37) r38

private theorem rows : check 20 1 21 38 lookup=true :=
  chain lookup row_0 row_1 row_2 row_3 row_4 row_5 row_6 row_7 row_8 row_9 row_10 row_11 row_12 row_13 row_14 row_15 row_16 row_17 row_18 row_19 row_20 row_21 row_22 row_23 row_24 row_25 row_26 row_27 row_28 row_29 row_30 row_31 row_32 row_33 row_34 row_35 row_36 row_37 row_38
private theorem stable : closedCheck 20 1 21 closed=true :=
  Cached.certify_closed masks_valid closed (by decide +kernel)
private theorem contained : ((closed 0 ||| lookup 38 0) == lookup 38 0)=true := by decide +kernel
private theorem certificate : upperCheck 20 1 21 38 lookup closed=true :=
  assemble rows stable contained

theorem cap_21 : extremalDegree 21=77 := by
  apply le_antisymm
  · apply from_previous (ε := 1) (b := 38) (by decide) (by decide)
    · have prior := HiddenDegree.Enumeration.Projected.CapTwenty.cap_20
      omega
    · exact upper_sound (d := 20) (by decide) (by decide) (by decide) lookup closed certificate
    · decide
  · apply checked_lower (d := 20) (ε := 1) (M := 21) (b := 38) (P := 567122)
      (by decide) (by decide) (by decide) (by decide) (by decide) lookup rows
    · unfold Has; decide +kernel
    · intro _; unfold Has; decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentyOne
