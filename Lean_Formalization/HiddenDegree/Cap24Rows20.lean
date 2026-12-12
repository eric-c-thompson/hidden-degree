import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_20_part_0 : piece 23 0 24 lookup 20 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_20_part_1 : piece 23 0 24 lookup 20 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_20_part_2 : piece 23 0 24 lookup 20 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_20_part_3 : piece 23 0 24 lookup 20 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_20_part_4 : piece 23 0 24 lookup 20 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_20 : rowCheck 23 0 24 lookup 20=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_20_part_0 row_20_part_1 row_20_part_2 row_20_part_3 row_20_part_4
private theorem row_21_part_0 : piece 23 0 24 lookup 21 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_21_part_1 : piece 23 0 24 lookup 21 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_21_part_2 : piece 23 0 24 lookup 21 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_21_part_3 : piece 23 0 24 lookup 21 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_21_part_4 : piece 23 0 24 lookup 21 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_21 : rowCheck 23 0 24 lookup 21=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_21_part_0 row_21_part_1 row_21_part_2 row_21_part_3 row_21_part_4
private theorem row_22_part_0 : piece 23 0 24 lookup 22 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_22_part_1 : piece 23 0 24 lookup 22 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_22_part_2 : piece 23 0 24 lookup 22 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_22_part_3 : piece 23 0 24 lookup 22 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_22_part_4 : piece 23 0 24 lookup 22 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_22 : rowCheck 23 0 24 lookup 22=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_22_part_0 row_22_part_1 row_22_part_2 row_22_part_3 row_22_part_4
private theorem row_23_part_0 : piece 23 0 24 lookup 23 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_23_part_1 : piece 23 0 24 lookup 23 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_23_part_2 : piece 23 0 24 lookup 23 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_23_part_3 : piece 23 0 24 lookup 23 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_23_part_4 : piece 23 0 24 lookup 23 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_23 : rowCheck 23 0 24 lookup 23=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_23_part_0 row_23_part_1 row_23_part_2 row_23_part_3 row_23_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
