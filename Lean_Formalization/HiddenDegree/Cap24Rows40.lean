import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_40_part_0 : piece 23 0 24 lookup 40 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_40_part_1 : piece 23 0 24 lookup 40 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_40_part_2 : piece 23 0 24 lookup 40 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_40_part_3 : piece 23 0 24 lookup 40 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_40_part_4 : piece 23 0 24 lookup 40 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_40 : rowCheck 23 0 24 lookup 40=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_40_part_0 row_40_part_1 row_40_part_2 row_40_part_3 row_40_part_4
private theorem row_41_part_0 : piece 23 0 24 lookup 41 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_41_part_1 : piece 23 0 24 lookup 41 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_41_part_2 : piece 23 0 24 lookup 41 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_41_part_3 : piece 23 0 24 lookup 41 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_41_part_4 : piece 23 0 24 lookup 41 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_41 : rowCheck 23 0 24 lookup 41=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_41_part_0 row_41_part_1 row_41_part_2 row_41_part_3 row_41_part_4
private theorem row_42_part_0 : piece 23 0 24 lookup 42 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_42_part_1 : piece 23 0 24 lookup 42 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_42_part_2 : piece 23 0 24 lookup 42 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_42_part_3 : piece 23 0 24 lookup 42 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_42_part_4 : piece 23 0 24 lookup 42 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_42 : rowCheck 23 0 24 lookup 42=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_42_part_0 row_42_part_1 row_42_part_2 row_42_part_3 row_42_part_4
private theorem row_43_part_0 : piece 23 0 24 lookup 43 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_43_part_1 : piece 23 0 24 lookup 43 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_43_part_2 : piece 23 0 24 lookup 43 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_43_part_3 : piece 23 0 24 lookup 43 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_43_part_4 : piece 23 0 24 lookup 43 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_43 : rowCheck 23 0 24 lookup 43=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_43_part_0 row_43_part_1 row_43_part_2 row_43_part_3 row_43_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
