import HiddenDegree.Cap25Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_33_part_0 : piece 24 1 25 lookup 33 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_33_part_1 : piece 24 1 25 lookup 33 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_33_part_2 : piece 24 1 25 lookup 33 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_33_part_3 : piece 24 1 25 lookup 33 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_33_part_4 : piece 24 1 25 lookup 33 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_33 : rowCheck 24 1 25 lookup 33=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_33_part_0 row_33_part_1 row_33_part_2 row_33_part_3 row_33_part_4
private theorem row_34_part_0 : piece 24 1 25 lookup 34 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_34_part_1 : piece 24 1 25 lookup 34 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_34_part_2 : piece 24 1 25 lookup 34 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_34_part_3 : piece 24 1 25 lookup 34 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_34_part_4 : piece 24 1 25 lookup 34 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_34 : rowCheck 24 1 25 lookup 34=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_34_part_0 row_34_part_1 row_34_part_2 row_34_part_3 row_34_part_4
private theorem row_35_part_0 : piece 24 1 25 lookup 35 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_35_part_1 : piece 24 1 25 lookup 35 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_35_part_2 : piece 24 1 25 lookup 35 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_35_part_3 : piece 24 1 25 lookup 35 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_35_part_4 : piece 24 1 25 lookup 35 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_35 : rowCheck 24 1 25 lookup 35=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_35_part_0 row_35_part_1 row_35_part_2 row_35_part_3 row_35_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFive
