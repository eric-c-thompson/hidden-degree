import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_0_part_0 : piece 23 0 24 lookup 0 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_0_part_1 : piece 23 0 24 lookup 0 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_0_part_2 : piece 23 0 24 lookup 0 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_0_part_3 : piece 23 0 24 lookup 0 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_0_part_4 : piece 23 0 24 lookup 0 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_0 : rowCheck 23 0 24 lookup 0=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_0_part_0 row_0_part_1 row_0_part_2 row_0_part_3 row_0_part_4
private theorem row_1_part_0 : piece 23 0 24 lookup 1 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_1_part_1 : piece 23 0 24 lookup 1 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_1_part_2 : piece 23 0 24 lookup 1 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_1_part_3 : piece 23 0 24 lookup 1 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_1_part_4 : piece 23 0 24 lookup 1 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_1 : rowCheck 23 0 24 lookup 1=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_1_part_0 row_1_part_1 row_1_part_2 row_1_part_3 row_1_part_4
private theorem row_2_part_0 : piece 23 0 24 lookup 2 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_2_part_1 : piece 23 0 24 lookup 2 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_2_part_2 : piece 23 0 24 lookup 2 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_2_part_3 : piece 23 0 24 lookup 2 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_2_part_4 : piece 23 0 24 lookup 2 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_2 : rowCheck 23 0 24 lookup 2=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_2_part_0 row_2_part_1 row_2_part_2 row_2_part_3 row_2_part_4
private theorem row_3_part_0 : piece 23 0 24 lookup 3 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_3_part_1 : piece 23 0 24 lookup 3 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_3_part_2 : piece 23 0 24 lookup 3 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_3_part_3 : piece 23 0 24 lookup 3 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_3_part_4 : piece 23 0 24 lookup 3 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_3 : rowCheck 23 0 24 lookup 3=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_3_part_0 row_3_part_1 row_3_part_2 row_3_part_3 row_3_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
