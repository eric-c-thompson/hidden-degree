import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_48_part_0 : piece 23 0 24 lookup 48 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_48_part_1 : piece 23 0 24 lookup 48 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_48_part_2 : piece 23 0 24 lookup 48 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_48_part_3 : piece 23 0 24 lookup 48 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_48_part_4 : piece 23 0 24 lookup 48 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_48 : rowCheck 23 0 24 lookup 48=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_48_part_0 row_48_part_1 row_48_part_2 row_48_part_3 row_48_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
