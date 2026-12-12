import HiddenDegree.Cap25Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_15_part_0 : piece 24 1 25 lookup 15 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_15_part_1 : piece 24 1 25 lookup 15 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_15_part_2 : piece 24 1 25 lookup 15 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_15_part_3 : piece 24 1 25 lookup 15 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_15_part_4 : piece 24 1 25 lookup 15 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_15 : rowCheck 24 1 25 lookup 15=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_15_part_0 row_15_part_1 row_15_part_2 row_15_part_3 row_15_part_4
private theorem row_16_part_0 : piece 24 1 25 lookup 16 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_16_part_1 : piece 24 1 25 lookup 16 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_16_part_2 : piece 24 1 25 lookup 16 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_16_part_3 : piece 24 1 25 lookup 16 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_16_part_4 : piece 24 1 25 lookup 16 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_16 : rowCheck 24 1 25 lookup 16=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_16_part_0 row_16_part_1 row_16_part_2 row_16_part_3 row_16_part_4
private theorem row_17_part_0 : piece 24 1 25 lookup 17 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_17_part_1 : piece 24 1 25 lookup 17 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_17_part_2 : piece 24 1 25 lookup 17 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_17_part_3 : piece 24 1 25 lookup 17 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_17_part_4 : piece 24 1 25 lookup 17 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_17 : rowCheck 24 1 25 lookup 17=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_17_part_0 row_17_part_1 row_17_part_2 row_17_part_3 row_17_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFive
