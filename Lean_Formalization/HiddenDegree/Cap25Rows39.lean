import HiddenDegree.Cap25Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_39_part_0 : piece 24 1 25 lookup 39 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_39_part_1 : piece 24 1 25 lookup 39 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_39_part_2 : piece 24 1 25 lookup 39 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_39_part_3 : piece 24 1 25 lookup 39 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_39_part_4 : piece 24 1 25 lookup 39 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_39 : rowCheck 24 1 25 lookup 39=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_39_part_0 row_39_part_1 row_39_part_2 row_39_part_3 row_39_part_4
private theorem row_40_part_0 : piece 24 1 25 lookup 40 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_40_part_1 : piece 24 1 25 lookup 40 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_40_part_2 : piece 24 1 25 lookup 40 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_40_part_3 : piece 24 1 25 lookup 40 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_40_part_4 : piece 24 1 25 lookup 40 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_40 : rowCheck 24 1 25 lookup 40=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_40_part_0 row_40_part_1 row_40_part_2 row_40_part_3 row_40_part_4
private theorem row_41_part_0 : piece 24 1 25 lookup 41 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_41_part_1 : piece 24 1 25 lookup 41 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_41_part_2 : piece 24 1 25 lookup 41 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_41_part_3 : piece 24 1 25 lookup 41 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_41_part_4 : piece 24 1 25 lookup 41 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_41 : rowCheck 24 1 25 lookup 41=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_41_part_0 row_41_part_1 row_41_part_2 row_41_part_3 row_41_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFive
