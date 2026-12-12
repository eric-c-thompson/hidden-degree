import HiddenDegree.Cap25Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_30_part_0 : piece 24 1 25 lookup 30 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_30_part_1 : piece 24 1 25 lookup 30 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_30_part_2 : piece 24 1 25 lookup 30 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_30_part_3 : piece 24 1 25 lookup 30 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_30_part_4 : piece 24 1 25 lookup 30 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_30 : rowCheck 24 1 25 lookup 30=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_30_part_0 row_30_part_1 row_30_part_2 row_30_part_3 row_30_part_4
private theorem row_31_part_0 : piece 24 1 25 lookup 31 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_31_part_1 : piece 24 1 25 lookup 31 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_31_part_2 : piece 24 1 25 lookup 31 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_31_part_3 : piece 24 1 25 lookup 31 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_31_part_4 : piece 24 1 25 lookup 31 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_31 : rowCheck 24 1 25 lookup 31=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_31_part_0 row_31_part_1 row_31_part_2 row_31_part_3 row_31_part_4
private theorem row_32_part_0 : piece 24 1 25 lookup 32 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_32_part_1 : piece 24 1 25 lookup 32 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_32_part_2 : piece 24 1 25 lookup 32 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_32_part_3 : piece 24 1 25 lookup 32 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_32_part_4 : piece 24 1 25 lookup 32 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_32 : rowCheck 24 1 25 lookup 32=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_32_part_0 row_32_part_1 row_32_part_2 row_32_part_3 row_32_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFive
