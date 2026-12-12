import HiddenDegree.Cap25Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFive
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_48_part_0 : piece 24 1 25 lookup 48 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_48_part_1 : piece 24 1 25 lookup 48 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_48_part_2 : piece 24 1 25 lookup 48 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_48_part_3 : piece 24 1 25 lookup 48 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_48_part_4 : piece 24 1 25 lookup 48 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_48 : rowCheck 24 1 25 lookup 48=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_48_part_0 row_48_part_1 row_48_part_2 row_48_part_3 row_48_part_4
private theorem row_49_part_0 : piece 24 1 25 lookup 49 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_49_part_1 : piece 24 1 25 lookup 49 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_49_part_2 : piece 24 1 25 lookup 49 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_49_part_3 : piece 24 1 25 lookup 49 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_49_part_4 : piece 24 1 25 lookup 49 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_49 : rowCheck 24 1 25 lookup 49=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_49_part_0 row_49_part_1 row_49_part_2 row_49_part_3 row_49_part_4
private theorem row_50_part_0 : piece 24 1 25 lookup 50 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_50_part_1 : piece 24 1 25 lookup 50 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_50_part_2 : piece 24 1 25 lookup 50 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_50_part_3 : piece 24 1 25 lookup 50 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_50_part_4 : piece 24 1 25 lookup 50 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_50 : rowCheck 24 1 25 lookup 50=true :=
  join_thirteen (d := 24) (ε := 1) (M := 25) (by decide) row_50_part_0 row_50_part_1 row_50_part_2 row_50_part_3 row_50_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFive
