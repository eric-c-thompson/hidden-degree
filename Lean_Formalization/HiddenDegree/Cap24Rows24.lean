import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_24_part_0 : piece 23 0 24 lookup 24 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_24_part_1 : piece 23 0 24 lookup 24 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_24_part_2 : piece 23 0 24 lookup 24 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_24_part_3 : piece 23 0 24 lookup 24 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_24_part_4 : piece 23 0 24 lookup 24 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_24 : rowCheck 23 0 24 lookup 24=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_24_part_0 row_24_part_1 row_24_part_2 row_24_part_3 row_24_part_4
private theorem row_25_part_0 : piece 23 0 24 lookup 25 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_25_part_1 : piece 23 0 24 lookup 25 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_25_part_2 : piece 23 0 24 lookup 25 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_25_part_3 : piece 23 0 24 lookup 25 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_25_part_4 : piece 23 0 24 lookup 25 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_25 : rowCheck 23 0 24 lookup 25=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_25_part_0 row_25_part_1 row_25_part_2 row_25_part_3 row_25_part_4
private theorem row_26_part_0 : piece 23 0 24 lookup 26 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_26_part_1 : piece 23 0 24 lookup 26 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_26_part_2 : piece 23 0 24 lookup 26 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_26_part_3 : piece 23 0 24 lookup 26 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_26_part_4 : piece 23 0 24 lookup 26 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_26 : rowCheck 23 0 24 lookup 26=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_26_part_0 row_26_part_1 row_26_part_2 row_26_part_3 row_26_part_4
private theorem row_27_part_0 : piece 23 0 24 lookup 27 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_27_part_1 : piece 23 0 24 lookup 27 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_27_part_2 : piece 23 0 24 lookup 27 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_27_part_3 : piece 23 0 24 lookup 27 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_27_part_4 : piece 23 0 24 lookup 27 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_27 : rowCheck 23 0 24 lookup 27=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_27_part_0 row_27_part_1 row_27_part_2 row_27_part_3 row_27_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
