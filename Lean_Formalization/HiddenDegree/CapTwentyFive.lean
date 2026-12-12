import HiddenDegree.ComputedRows
import HiddenDegree.SuccessiveCaps
import HiddenDegree.ThirteenEndpoints
import HiddenDegree.ParallelCount
import HiddenDegree.CapTwentyFour
import HiddenDegree.Cap25Rows0
import HiddenDegree.Cap25Rows3
import HiddenDegree.Cap25Rows6
import HiddenDegree.Cap25Rows9
import HiddenDegree.Cap25Rows12
import HiddenDegree.Cap25Rows15
import HiddenDegree.Cap25Rows18
import HiddenDegree.Cap25Rows21
import HiddenDegree.Cap25Rows24
import HiddenDegree.Cap25Rows27
import HiddenDegree.Cap25Rows30
import HiddenDegree.Cap25Rows33
import HiddenDegree.Cap25Rows36
import HiddenDegree.Cap25Rows39
import HiddenDegree.Cap25Rows42
import HiddenDegree.Cap25Rows45
import HiddenDegree.Cap25Rows48
import HiddenDegree.Cap25Rows51

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem abstract_rows (f : Nat → Nat → Nat)
    (r0 : rowCheck 24 1 25 f 0=true)
    (r1 : rowCheck 24 1 25 f 1=true)
    (r2 : rowCheck 24 1 25 f 2=true)
    (r3 : rowCheck 24 1 25 f 3=true)
    (r4 : rowCheck 24 1 25 f 4=true)
    (r5 : rowCheck 24 1 25 f 5=true)
    (r6 : rowCheck 24 1 25 f 6=true)
    (r7 : rowCheck 24 1 25 f 7=true)
    (r8 : rowCheck 24 1 25 f 8=true)
    (r9 : rowCheck 24 1 25 f 9=true)
    (r10 : rowCheck 24 1 25 f 10=true)
    (r11 : rowCheck 24 1 25 f 11=true)
    (r12 : rowCheck 24 1 25 f 12=true)
    (r13 : rowCheck 24 1 25 f 13=true)
    (r14 : rowCheck 24 1 25 f 14=true)
    (r15 : rowCheck 24 1 25 f 15=true)
    (r16 : rowCheck 24 1 25 f 16=true)
    (r17 : rowCheck 24 1 25 f 17=true)
    (r18 : rowCheck 24 1 25 f 18=true)
    (r19 : rowCheck 24 1 25 f 19=true)
    (r20 : rowCheck 24 1 25 f 20=true)
    (r21 : rowCheck 24 1 25 f 21=true)
    (r22 : rowCheck 24 1 25 f 22=true)
    (r23 : rowCheck 24 1 25 f 23=true)
    (r24 : rowCheck 24 1 25 f 24=true)
    (r25 : rowCheck 24 1 25 f 25=true)
    (r26 : rowCheck 24 1 25 f 26=true)
    (r27 : rowCheck 24 1 25 f 27=true)
    (r28 : rowCheck 24 1 25 f 28=true)
    (r29 : rowCheck 24 1 25 f 29=true)
    (r30 : rowCheck 24 1 25 f 30=true)
    (r31 : rowCheck 24 1 25 f 31=true)
    (r32 : rowCheck 24 1 25 f 32=true)
    (r33 : rowCheck 24 1 25 f 33=true)
    (r34 : rowCheck 24 1 25 f 34=true)
    (r35 : rowCheck 24 1 25 f 35=true)
    (r36 : rowCheck 24 1 25 f 36=true)
    (r37 : rowCheck 24 1 25 f 37=true)
    (r38 : rowCheck 24 1 25 f 38=true)
    (r39 : rowCheck 24 1 25 f 39=true)
    (r40 : rowCheck 24 1 25 f 40=true)
    (r41 : rowCheck 24 1 25 f 41=true)
    (r42 : rowCheck 24 1 25 f 42=true)
    (r43 : rowCheck 24 1 25 f 43=true)
    (r44 : rowCheck 24 1 25 f 44=true)
    (r45 : rowCheck 24 1 25 f 45=true)
    (r46 : rowCheck 24 1 25 f 46=true)
    (r47 : rowCheck 24 1 25 f 47=true)
    (r48 : rowCheck 24 1 25 f 48=true)
    (r49 : rowCheck 24 1 25 f 49=true)
    (r50 : rowCheck 24 1 25 f 50=true)
    (r51 : rowCheck 24 1 25 f 51=true) :
    check 24 1 25 51 f=true :=
  add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (first_row r0) r1) r2) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12) r13) r14) r15) r16) r17) r18) r19) r20) r21) r22) r23) r24) r25) r26) r27) r28) r29) r30) r31) r32) r33) r34) r35) r36) r37) r38) r39) r40) r41) r42) r43) r44) r45) r46) r47) r48) r49) r50) r51

private theorem rows : check 24 1 25 51 lookup=true :=
  abstract_rows lookup row_0 row_1 row_2 row_3 row_4 row_5 row_6 row_7 row_8 row_9 row_10 row_11 row_12 row_13 row_14 row_15 row_16 row_17 row_18 row_19 row_20 row_21 row_22 row_23 row_24 row_25 row_26 row_27 row_28 row_29 row_30 row_31 row_32 row_33 row_34 row_35 row_36 row_37 row_38 row_39 row_40 row_41 row_42 row_43 row_44 row_45 row_46 row_47 row_48 row_49 row_50 row_51

private theorem stable_part_0 : piece 24 1 25 (fun _ => closed) 12 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_part_1 : piece 24 1 25 (fun _ => closed) 12 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_part_2 : piece 24 1 25 (fun _ => closed) 12 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_part_3 : piece 24 1 25 (fun _ => closed) 12 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_part_4 : piece 24 1 25 (fun _ => closed) 12 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable : closedCheck 24 1 25 closed=true :=
  close_thirteen (d := 24) (ε := 1) (M := 25) (by decide) closed (join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) stable_part_0 stable_part_1 stable_part_2 stable_part_3 stable_part_4)
private theorem contained : ((closed 0 ||| lookup 51 0) == lookup 51 0)=true := by decide +kernel
private theorem certificate : upperCheck 24 1 25 51 lookup closed=true :=
  assemble rows stable contained

theorem cap_25 : extremalDegree 25=103 := by
  apply le_antisymm
  · apply from_previous (ε := 1) (b := 51) (by decide) (by decide)
    · have prev := HiddenDegree.Enumeration.Projected.CapTwentyFour.cap_24
      omega
    · exact upper_sound (d := 24) (by decide) (by decide) (by decide) lookup closed certificate
    · decide
  · apply lower_by_difference (d := 24) (ε := 1) (M := 25) (b := 51)
      (by decide) (by decide) (by decide) (by decide) (by decide) lookup rows
    decide +kernel

theorem spectrum_count : (paritySpectra 1 25).card=2752570 := by
  rw [ParallelCount.checked_count (d := 24) (b := 51) (ε := 1) (M := 25)
    (by decide) (by decide) (by decide) (by decide) (by decide) lookup closed certificate]
  decide +kernel

end HiddenDegree.Enumeration.Projected.CapTwentyFive
