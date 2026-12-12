import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_16_part_0 : piece 23 0 24 lookup 16 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_16_part_1 : piece 23 0 24 lookup 16 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_16_part_2 : piece 23 0 24 lookup 16 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_16_part_3 : piece 23 0 24 lookup 16 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_16_part_4 : piece 23 0 24 lookup 16 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_16 : rowCheck 23 0 24 lookup 16=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_16_part_0 row_16_part_1 row_16_part_2 row_16_part_3 row_16_part_4
private theorem row_17_part_0 : piece 23 0 24 lookup 17 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_17_part_1 : piece 23 0 24 lookup 17 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_17_part_2 : piece 23 0 24 lookup 17 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_17_part_3 : piece 23 0 24 lookup 17 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_17_part_4 : piece 23 0 24 lookup 17 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_17 : rowCheck 23 0 24 lookup 17=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_17_part_0 row_17_part_1 row_17_part_2 row_17_part_3 row_17_part_4
private theorem row_18_part_0 : piece 23 0 24 lookup 18 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_18_part_1 : piece 23 0 24 lookup 18 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_18_part_2 : piece 23 0 24 lookup 18 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_18_part_3 : piece 23 0 24 lookup 18 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_18_part_4 : piece 23 0 24 lookup 18 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_18 : rowCheck 23 0 24 lookup 18=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_18_part_0 row_18_part_1 row_18_part_2 row_18_part_3 row_18_part_4
private theorem row_19_part_0 : piece 23 0 24 lookup 19 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_19_part_1 : piece 23 0 24 lookup 19 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_19_part_2 : piece 23 0 24 lookup 19 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_19_part_3 : piece 23 0 24 lookup 19 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_19_part_4 : piece 23 0 24 lookup 19 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_19 : rowCheck 23 0 24 lookup 19=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_19_part_0 row_19_part_1 row_19_part_2 row_19_part_3 row_19_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
