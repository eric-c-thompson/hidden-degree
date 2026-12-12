import HiddenDegree.Cap25Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_27_part_0 : piece 24 1 25 lookup 27 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_27_part_1 : piece 24 1 25 lookup 27 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_27_part_2 : piece 24 1 25 lookup 27 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_27_part_3 : piece 24 1 25 lookup 27 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_27_part_4 : piece 24 1 25 lookup 27 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_27 : rowCheck 24 1 25 lookup 27=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_27_part_0 row_27_part_1 row_27_part_2 row_27_part_3 row_27_part_4
private theorem row_28_part_0 : piece 24 1 25 lookup 28 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_28_part_1 : piece 24 1 25 lookup 28 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_28_part_2 : piece 24 1 25 lookup 28 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_28_part_3 : piece 24 1 25 lookup 28 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_28_part_4 : piece 24 1 25 lookup 28 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_28 : rowCheck 24 1 25 lookup 28=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_28_part_0 row_28_part_1 row_28_part_2 row_28_part_3 row_28_part_4
private theorem row_29_part_0 : piece 24 1 25 lookup 29 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_29_part_1 : piece 24 1 25 lookup 29 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_29_part_2 : piece 24 1 25 lookup 29 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_29_part_3 : piece 24 1 25 lookup 29 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_29_part_4 : piece 24 1 25 lookup 29 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_29 : rowCheck 24 1 25 lookup 29=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_29_part_0 row_29_part_1 row_29_part_2 row_29_part_3 row_29_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFive
