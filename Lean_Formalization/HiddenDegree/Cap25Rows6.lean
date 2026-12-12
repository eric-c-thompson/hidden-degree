import HiddenDegree.Cap25Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_6_part_0 : piece 24 1 25 lookup 6 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_6_part_1 : piece 24 1 25 lookup 6 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_6_part_2 : piece 24 1 25 lookup 6 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_6_part_3 : piece 24 1 25 lookup 6 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_6_part_4 : piece 24 1 25 lookup 6 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_6 : rowCheck 24 1 25 lookup 6=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_6_part_0 row_6_part_1 row_6_part_2 row_6_part_3 row_6_part_4
private theorem row_7_part_0 : piece 24 1 25 lookup 7 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_7_part_1 : piece 24 1 25 lookup 7 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_7_part_2 : piece 24 1 25 lookup 7 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_7_part_3 : piece 24 1 25 lookup 7 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_7_part_4 : piece 24 1 25 lookup 7 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_7 : rowCheck 24 1 25 lookup 7=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_7_part_0 row_7_part_1 row_7_part_2 row_7_part_3 row_7_part_4
private theorem row_8_part_0 : piece 24 1 25 lookup 8 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_8_part_1 : piece 24 1 25 lookup 8 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_8_part_2 : piece 24 1 25 lookup 8 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_8_part_3 : piece 24 1 25 lookup 8 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_8_part_4 : piece 24 1 25 lookup 8 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_8 : rowCheck 24 1 25 lookup 8=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_8_part_0 row_8_part_1 row_8_part_2 row_8_part_3 row_8_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFive
