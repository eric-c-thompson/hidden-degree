import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_12_part_0 : piece 23 0 24 lookup 12 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_12_part_1 : piece 23 0 24 lookup 12 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_12_part_2 : piece 23 0 24 lookup 12 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_12_part_3 : piece 23 0 24 lookup 12 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_12_part_4 : piece 23 0 24 lookup 12 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_12 : rowCheck 23 0 24 lookup 12=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_12_part_0 row_12_part_1 row_12_part_2 row_12_part_3 row_12_part_4
private theorem row_13_part_0 : piece 23 0 24 lookup 13 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_13_part_1 : piece 23 0 24 lookup 13 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_13_part_2 : piece 23 0 24 lookup 13 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_13_part_3 : piece 23 0 24 lookup 13 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_13_part_4 : piece 23 0 24 lookup 13 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_13 : rowCheck 23 0 24 lookup 13=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_13_part_0 row_13_part_1 row_13_part_2 row_13_part_3 row_13_part_4
private theorem row_14_part_0 : piece 23 0 24 lookup 14 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_14_part_1 : piece 23 0 24 lookup 14 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_14_part_2 : piece 23 0 24 lookup 14 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_14_part_3 : piece 23 0 24 lookup 14 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_14_part_4 : piece 23 0 24 lookup 14 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_14 : rowCheck 23 0 24 lookup 14=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_14_part_0 row_14_part_1 row_14_part_2 row_14_part_3 row_14_part_4
private theorem row_15_part_0 : piece 23 0 24 lookup 15 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_15_part_1 : piece 23 0 24 lookup 15 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_15_part_2 : piece 23 0 24 lookup 15 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_15_part_3 : piece 23 0 24 lookup 15 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_15_part_4 : piece 23 0 24 lookup 15 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_15 : rowCheck 23 0 24 lookup 15=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_15_part_0 row_15_part_1 row_15_part_2 row_15_part_3 row_15_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
