import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_36_part_0 : piece 23 0 24 lookup 36 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_36_part_1 : piece 23 0 24 lookup 36 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_36_part_2 : piece 23 0 24 lookup 36 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_36_part_3 : piece 23 0 24 lookup 36 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_36_part_4 : piece 23 0 24 lookup 36 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_36 : rowCheck 23 0 24 lookup 36=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_36_part_0 row_36_part_1 row_36_part_2 row_36_part_3 row_36_part_4
private theorem row_37_part_0 : piece 23 0 24 lookup 37 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_37_part_1 : piece 23 0 24 lookup 37 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_37_part_2 : piece 23 0 24 lookup 37 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_37_part_3 : piece 23 0 24 lookup 37 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_37_part_4 : piece 23 0 24 lookup 37 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_37 : rowCheck 23 0 24 lookup 37=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_37_part_0 row_37_part_1 row_37_part_2 row_37_part_3 row_37_part_4
private theorem row_38_part_0 : piece 23 0 24 lookup 38 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_38_part_1 : piece 23 0 24 lookup 38 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_38_part_2 : piece 23 0 24 lookup 38 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_38_part_3 : piece 23 0 24 lookup 38 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_38_part_4 : piece 23 0 24 lookup 38 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_38 : rowCheck 23 0 24 lookup 38=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_38_part_0 row_38_part_1 row_38_part_2 row_38_part_3 row_38_part_4
private theorem row_39_part_0 : piece 23 0 24 lookup 39 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_39_part_1 : piece 23 0 24 lookup 39 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_39_part_2 : piece 23 0 24 lookup 39 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_39_part_3 : piece 23 0 24 lookup 39 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_39_part_4 : piece 23 0 24 lookup 39 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_39 : rowCheck 23 0 24 lookup 39=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_39_part_0 row_39_part_1 row_39_part_2 row_39_part_3 row_39_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
