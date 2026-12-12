import HiddenDegree.ComputedRows
import HiddenDegree.SuccessiveCaps
import HiddenDegree.ThirteenEndpoints
import HiddenDegree.CapTwentyThree
import HiddenDegree.Cap24Rows0
import HiddenDegree.Cap24Rows4
import HiddenDegree.Cap24Rows8
import HiddenDegree.Cap24Rows12
import HiddenDegree.Cap24Rows16
import HiddenDegree.Cap24Rows20
import HiddenDegree.Cap24Rows24
import HiddenDegree.Cap24Rows28
import HiddenDegree.Cap24Rows32
import HiddenDegree.Cap24Rows36
import HiddenDegree.Cap24Rows40
import HiddenDegree.Cap24Rows44
import HiddenDegree.Cap24Rows48

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem abstract_rows (f : Nat → Nat → Nat)
    (r0 : rowCheck 23 0 24 f 0=true)
    (r1 : rowCheck 23 0 24 f 1=true)
    (r2 : rowCheck 23 0 24 f 2=true)
    (r3 : rowCheck 23 0 24 f 3=true)
    (r4 : rowCheck 23 0 24 f 4=true)
    (r5 : rowCheck 23 0 24 f 5=true)
    (r6 : rowCheck 23 0 24 f 6=true)
    (r7 : rowCheck 23 0 24 f 7=true)
    (r8 : rowCheck 23 0 24 f 8=true)
    (r9 : rowCheck 23 0 24 f 9=true)
    (r10 : rowCheck 23 0 24 f 10=true)
    (r11 : rowCheck 23 0 24 f 11=true)
    (r12 : rowCheck 23 0 24 f 12=true)
    (r13 : rowCheck 23 0 24 f 13=true)
    (r14 : rowCheck 23 0 24 f 14=true)
    (r15 : rowCheck 23 0 24 f 15=true)
    (r16 : rowCheck 23 0 24 f 16=true)
    (r17 : rowCheck 23 0 24 f 17=true)
    (r18 : rowCheck 23 0 24 f 18=true)
    (r19 : rowCheck 23 0 24 f 19=true)
    (r20 : rowCheck 23 0 24 f 20=true)
    (r21 : rowCheck 23 0 24 f 21=true)
    (r22 : rowCheck 23 0 24 f 22=true)
    (r23 : rowCheck 23 0 24 f 23=true)
    (r24 : rowCheck 23 0 24 f 24=true)
    (r25 : rowCheck 23 0 24 f 25=true)
    (r26 : rowCheck 23 0 24 f 26=true)
    (r27 : rowCheck 23 0 24 f 27=true)
    (r28 : rowCheck 23 0 24 f 28=true)
    (r29 : rowCheck 23 0 24 f 29=true)
    (r30 : rowCheck 23 0 24 f 30=true)
    (r31 : rowCheck 23 0 24 f 31=true)
    (r32 : rowCheck 23 0 24 f 32=true)
    (r33 : rowCheck 23 0 24 f 33=true)
    (r34 : rowCheck 23 0 24 f 34=true)
    (r35 : rowCheck 23 0 24 f 35=true)
    (r36 : rowCheck 23 0 24 f 36=true)
    (r37 : rowCheck 23 0 24 f 37=true)
    (r38 : rowCheck 23 0 24 f 38=true)
    (r39 : rowCheck 23 0 24 f 39=true)
    (r40 : rowCheck 23 0 24 f 40=true)
    (r41 : rowCheck 23 0 24 f 41=true)
    (r42 : rowCheck 23 0 24 f 42=true)
    (r43 : rowCheck 23 0 24 f 43=true)
    (r44 : rowCheck 23 0 24 f 44=true)
    (r45 : rowCheck 23 0 24 f 45=true)
    (r46 : rowCheck 23 0 24 f 46=true)
    (r47 : rowCheck 23 0 24 f 47=true)
    (r48 : rowCheck 23 0 24 f 48=true) :
    check 23 0 24 48 f=true :=
  add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (first_row r0) r1) r2) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12) r13) r14) r15) r16) r17) r18) r19) r20) r21) r22) r23) r24) r25) r26) r27) r28) r29) r30) r31) r32) r33) r34) r35) r36) r37) r38) r39) r40) r41) r42) r43) r44) r45) r46) r47) r48

private theorem rows : check 23 0 24 48 lookup=true :=
  abstract_rows lookup row_0 row_1 row_2 row_3 row_4 row_5 row_6 row_7 row_8 row_9 row_10 row_11 row_12 row_13 row_14 row_15 row_16 row_17 row_18 row_19 row_20 row_21 row_22 row_23 row_24 row_25 row_26 row_27 row_28 row_29 row_30 row_31 row_32 row_33 row_34 row_35 row_36 row_37 row_38 row_39 row_40 row_41 row_42 row_43 row_44 row_45 row_46 row_47 row_48

private theorem stable_part_0 : piece 23 0 24 (fun _ => closed) 12 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_part_1 : piece 23 0 24 (fun _ => closed) 12 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_part_2 : piece 23 0 24 (fun _ => closed) 12 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_part_3 : piece 23 0 24 (fun _ => closed) 12 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_part_4 : piece 23 0 24 (fun _ => closed) 12 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable : closedCheck 23 0 24 closed=true :=
  close_thirteen (d := 23) (ε := 0) (M := 24) (by decide) closed (join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) stable_part_0 stable_part_1 stable_part_2 stable_part_3 stable_part_4)
private theorem contained : ((closed 1 ||| lookup 48 1) == lookup 48 1)=true := by decide +kernel
private theorem certificate : upperCheck 23 0 24 48 lookup closed=true :=
  assemble rows stable contained

theorem cap_24 : extremalDegree 24=96 := by
  apply le_antisymm
  · apply from_previous (ε := 0) (b := 48) (by decide) (by decide)
    · have prev := HiddenDegree.Enumeration.Projected.CapTwentyThree.cap_23
      omega
    · exact upper_sound (d := 23) (by decide) (by decide) (by decide) lookup closed certificate
    · decide
  · apply lower_by_difference (d := 23) (ε := 0) (M := 24) (b := 48)
      (by decide) (by decide) (by decide) (by decide) (by decide) lookup rows
    decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentyFour
