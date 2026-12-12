import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_4_part_0 : piece 23 0 24 lookup 4 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_4_part_1 : piece 23 0 24 lookup 4 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_4_part_2 : piece 23 0 24 lookup 4 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_4_part_3 : piece 23 0 24 lookup 4 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_4_part_4 : piece 23 0 24 lookup 4 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_4 : rowCheck 23 0 24 lookup 4=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_4_part_0 row_4_part_1 row_4_part_2 row_4_part_3 row_4_part_4
private theorem row_5_part_0 : piece 23 0 24 lookup 5 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_5_part_1 : piece 23 0 24 lookup 5 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_5_part_2 : piece 23 0 24 lookup 5 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_5_part_3 : piece 23 0 24 lookup 5 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_5_part_4 : piece 23 0 24 lookup 5 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_5 : rowCheck 23 0 24 lookup 5=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_5_part_0 row_5_part_1 row_5_part_2 row_5_part_3 row_5_part_4
private theorem row_6_part_0 : piece 23 0 24 lookup 6 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_6_part_1 : piece 23 0 24 lookup 6 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_6_part_2 : piece 23 0 24 lookup 6 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_6_part_3 : piece 23 0 24 lookup 6 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_6_part_4 : piece 23 0 24 lookup 6 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_6 : rowCheck 23 0 24 lookup 6=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_6_part_0 row_6_part_1 row_6_part_2 row_6_part_3 row_6_part_4
private theorem row_7_part_0 : piece 23 0 24 lookup 7 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_7_part_1 : piece 23 0 24 lookup 7 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_7_part_2 : piece 23 0 24 lookup 7 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_7_part_3 : piece 23 0 24 lookup 7 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_7_part_4 : piece 23 0 24 lookup 7 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_7 : rowCheck 23 0 24 lookup 7=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_7_part_0 row_7_part_1 row_7_part_2 row_7_part_3 row_7_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
