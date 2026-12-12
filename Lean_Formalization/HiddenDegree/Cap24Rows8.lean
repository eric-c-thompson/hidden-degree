import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_8_part_0 : piece 23 0 24 lookup 8 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_8_part_1 : piece 23 0 24 lookup 8 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_8_part_2 : piece 23 0 24 lookup 8 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_8_part_3 : piece 23 0 24 lookup 8 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_8_part_4 : piece 23 0 24 lookup 8 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_8 : rowCheck 23 0 24 lookup 8=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_8_part_0 row_8_part_1 row_8_part_2 row_8_part_3 row_8_part_4
private theorem row_9_part_0 : piece 23 0 24 lookup 9 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_9_part_1 : piece 23 0 24 lookup 9 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_9_part_2 : piece 23 0 24 lookup 9 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_9_part_3 : piece 23 0 24 lookup 9 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_9_part_4 : piece 23 0 24 lookup 9 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_9 : rowCheck 23 0 24 lookup 9=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_9_part_0 row_9_part_1 row_9_part_2 row_9_part_3 row_9_part_4
private theorem row_10_part_0 : piece 23 0 24 lookup 10 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_10_part_1 : piece 23 0 24 lookup 10 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_10_part_2 : piece 23 0 24 lookup 10 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_10_part_3 : piece 23 0 24 lookup 10 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_10_part_4 : piece 23 0 24 lookup 10 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_10 : rowCheck 23 0 24 lookup 10=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_10_part_0 row_10_part_1 row_10_part_2 row_10_part_3 row_10_part_4
private theorem row_11_part_0 : piece 23 0 24 lookup 11 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_11_part_1 : piece 23 0 24 lookup 11 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_11_part_2 : piece 23 0 24 lookup 11 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_11_part_3 : piece 23 0 24 lookup 11 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_11_part_4 : piece 23 0 24 lookup 11 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_11 : rowCheck 23 0 24 lookup 11=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_11_part_0 row_11_part_1 row_11_part_2 row_11_part_3 row_11_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
