import HiddenDegree.Cap25Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_18_part_0 : piece 24 1 25 lookup 18 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_18_part_1 : piece 24 1 25 lookup 18 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_18_part_2 : piece 24 1 25 lookup 18 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_18_part_3 : piece 24 1 25 lookup 18 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_18_part_4 : piece 24 1 25 lookup 18 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_18 : rowCheck 24 1 25 lookup 18=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_18_part_0 row_18_part_1 row_18_part_2 row_18_part_3 row_18_part_4
private theorem row_19_part_0 : piece 24 1 25 lookup 19 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_19_part_1 : piece 24 1 25 lookup 19 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_19_part_2 : piece 24 1 25 lookup 19 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_19_part_3 : piece 24 1 25 lookup 19 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_19_part_4 : piece 24 1 25 lookup 19 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_19 : rowCheck 24 1 25 lookup 19=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_19_part_0 row_19_part_1 row_19_part_2 row_19_part_3 row_19_part_4
private theorem row_20_part_0 : piece 24 1 25 lookup 20 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_20_part_1 : piece 24 1 25 lookup 20 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_20_part_2 : piece 24 1 25 lookup 20 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_20_part_3 : piece 24 1 25 lookup 20 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_20_part_4 : piece 24 1 25 lookup 20 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_20 : rowCheck 24 1 25 lookup 20=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_20_part_0 row_20_part_1 row_20_part_2 row_20_part_3 row_20_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFive
