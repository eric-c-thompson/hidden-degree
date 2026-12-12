import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_28_part_0 : piece 23 0 24 lookup 28 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_28_part_1 : piece 23 0 24 lookup 28 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_28_part_2 : piece 23 0 24 lookup 28 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_28_part_3 : piece 23 0 24 lookup 28 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_28_part_4 : piece 23 0 24 lookup 28 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_28 : rowCheck 23 0 24 lookup 28=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_28_part_0 row_28_part_1 row_28_part_2 row_28_part_3 row_28_part_4
private theorem row_29_part_0 : piece 23 0 24 lookup 29 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_29_part_1 : piece 23 0 24 lookup 29 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_29_part_2 : piece 23 0 24 lookup 29 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_29_part_3 : piece 23 0 24 lookup 29 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_29_part_4 : piece 23 0 24 lookup 29 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_29 : rowCheck 23 0 24 lookup 29=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_29_part_0 row_29_part_1 row_29_part_2 row_29_part_3 row_29_part_4
private theorem row_30_part_0 : piece 23 0 24 lookup 30 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_30_part_1 : piece 23 0 24 lookup 30 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_30_part_2 : piece 23 0 24 lookup 30 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_30_part_3 : piece 23 0 24 lookup 30 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_30_part_4 : piece 23 0 24 lookup 30 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_30 : rowCheck 23 0 24 lookup 30=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_30_part_0 row_30_part_1 row_30_part_2 row_30_part_3 row_30_part_4
private theorem row_31_part_0 : piece 23 0 24 lookup 31 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_31_part_1 : piece 23 0 24 lookup 31 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_31_part_2 : piece 23 0 24 lookup 31 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_31_part_3 : piece 23 0 24 lookup 31 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_31_part_4 : piece 23 0 24 lookup 31 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_31 : rowCheck 23 0 24 lookup 31=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_31_part_0 row_31_part_1 row_31_part_2 row_31_part_3 row_31_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
