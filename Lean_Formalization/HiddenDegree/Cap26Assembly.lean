import HiddenDegree.Cap26Budget3

namespace HiddenDegree.Enumeration.Projected.CapTwentySix

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

/-- Keep the table abstract when assembling successive ascent bounds. -/
private theorem chain (f : Nat → Nat → Nat)
    (r0 : rowCheck 25 0 26 f 0=true)
    (r1 : rowCheck 25 0 26 f 1=true)
    (r2 : rowCheck 25 0 26 f 2=true)
    (r3 : rowCheck 25 0 26 f 3=true)
    (r4 : rowCheck 25 0 26 f 4=true)
    (r5 : rowCheck 25 0 26 f 5=true)
    (r6 : rowCheck 25 0 26 f 6=true)
    (r7 : rowCheck 25 0 26 f 7=true)
    (r8 : rowCheck 25 0 26 f 8=true)
    (r9 : rowCheck 25 0 26 f 9=true)
    (r10 : rowCheck 25 0 26 f 10=true)
    (r11 : rowCheck 25 0 26 f 11=true)
    (r12 : rowCheck 25 0 26 f 12=true)
    (r13 : rowCheck 25 0 26 f 13=true)
    (r14 : rowCheck 25 0 26 f 14=true)
    (r15 : rowCheck 25 0 26 f 15=true)
    (r16 : rowCheck 25 0 26 f 16=true)
    (r17 : rowCheck 25 0 26 f 17=true)
    (r18 : rowCheck 25 0 26 f 18=true)
    (r19 : rowCheck 25 0 26 f 19=true)
    (r20 : rowCheck 25 0 26 f 20=true)
    (r21 : rowCheck 25 0 26 f 21=true)
    (r22 : rowCheck 25 0 26 f 22=true)
    (r23 : rowCheck 25 0 26 f 23=true)
    (r24 : rowCheck 25 0 26 f 24=true)
    (r25 : rowCheck 25 0 26 f 25=true)
    (r26 : rowCheck 25 0 26 f 26=true)
    (r27 : rowCheck 25 0 26 f 27=true)
    (r28 : rowCheck 25 0 26 f 28=true)
    (r29 : rowCheck 25 0 26 f 29=true)
    (r30 : rowCheck 25 0 26 f 30=true)
    (r31 : rowCheck 25 0 26 f 31=true)
    (r32 : rowCheck 25 0 26 f 32=true)
    (r33 : rowCheck 25 0 26 f 33=true)
    (r34 : rowCheck 25 0 26 f 34=true)
    (r35 : rowCheck 25 0 26 f 35=true)
    (r36 : rowCheck 25 0 26 f 36=true)
    (r37 : rowCheck 25 0 26 f 37=true)
    (r38 : rowCheck 25 0 26 f 38=true)
    (r39 : rowCheck 25 0 26 f 39=true)
    (r40 : rowCheck 25 0 26 f 40=true)
    (r41 : rowCheck 25 0 26 f 41=true)
    (r42 : rowCheck 25 0 26 f 42=true)
    (r43 : rowCheck 25 0 26 f 43=true)
    (r44 : rowCheck 25 0 26 f 44=true)
    (r45 : rowCheck 25 0 26 f 45=true)
    (r46 : rowCheck 25 0 26 f 46=true)
    (r47 : rowCheck 25 0 26 f 47=true)
    (r48 : rowCheck 25 0 26 f 48=true)
    (r49 : rowCheck 25 0 26 f 49=true)
    (r50 : rowCheck 25 0 26 f 50=true)
    (r51 : rowCheck 25 0 26 f 51=true)
    (r52 : rowCheck 25 0 26 f 52=true)
    (r53 : rowCheck 25 0 26 f 53=true)
    (r54 : rowCheck 25 0 26 f 54=true) :
    check 25 0 26 54 f=true :=
  add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (add_row (first_row r0) r1) r2) r3) r4) r5) r6) r7) r8) r9) r10) r11) r12) r13) r14) r15) r16) r17) r18) r19) r20) r21) r22) r23) r24) r25) r26) r27) r28) r29) r30) r31) r32) r33) r34) r35) r36) r37) r38) r39) r40) r41) r42) r43) r44) r45) r46) r47) r48) r49) r50) r51) r52) r53) r54

theorem rows : check 25 0 26 54 lookup=true :=
  chain lookup row_0 row_1 row_2 row_3 row_4 row_5 row_6 row_7 row_8 row_9 row_10 row_11 row_12 row_13 row_14 row_15 row_16 row_17 row_18 row_19 row_20 row_21 row_22 row_23 row_24 row_25 row_26 row_27 row_28 row_29 row_30 row_31 row_32 row_33 row_34 row_35 row_36 row_37 row_38 row_39 row_40 row_41 row_42 row_43 row_44 row_45 row_46 row_47 row_48 row_49 row_50 row_51 row_52 row_53 row_54

end HiddenDegree.Enumeration.Projected.CapTwentySix
