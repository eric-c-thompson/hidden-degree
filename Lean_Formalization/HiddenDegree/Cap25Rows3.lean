import HiddenDegree.Cap25Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_3_part_0 : piece 24 1 25 lookup 3 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_3_part_1 : piece 24 1 25 lookup 3 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_3_part_2 : piece 24 1 25 lookup 3 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_3_part_3 : piece 24 1 25 lookup 3 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_3_part_4 : piece 24 1 25 lookup 3 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_3 : rowCheck 24 1 25 lookup 3=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_3_part_0 row_3_part_1 row_3_part_2 row_3_part_3 row_3_part_4
private theorem row_4_part_0 : piece 24 1 25 lookup 4 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_4_part_1 : piece 24 1 25 lookup 4 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_4_part_2 : piece 24 1 25 lookup 4 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_4_part_3 : piece 24 1 25 lookup 4 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_4_part_4 : piece 24 1 25 lookup 4 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_4 : rowCheck 24 1 25 lookup 4=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_4_part_0 row_4_part_1 row_4_part_2 row_4_part_3 row_4_part_4
private theorem row_5_part_0 : piece 24 1 25 lookup 5 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_5_part_1 : piece 24 1 25 lookup 5 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_5_part_2 : piece 24 1 25 lookup 5 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_5_part_3 : piece 24 1 25 lookup 5 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_5_part_4 : piece 24 1 25 lookup 5 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_5 : rowCheck 24 1 25 lookup 5=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_5_part_0 row_5_part_1 row_5_part_2 row_5_part_3 row_5_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFive
