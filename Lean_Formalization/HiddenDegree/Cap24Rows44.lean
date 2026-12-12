import HiddenDegree.Cap24Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyFour
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem row_44_part_0 : piece 23 0 24 lookup 44 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_44_part_1 : piece 23 0 24 lookup 44 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_44_part_2 : piece 23 0 24 lookup 44 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_44_part_3 : piece 23 0 24 lookup 44 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_44_part_4 : piece 23 0 24 lookup 44 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_44 : rowCheck 23 0 24 lookup 44=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_44_part_0 row_44_part_1 row_44_part_2 row_44_part_3 row_44_part_4
private theorem row_45_part_0 : piece 23 0 24 lookup 45 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_45_part_1 : piece 23 0 24 lookup 45 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_45_part_2 : piece 23 0 24 lookup 45 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_45_part_3 : piece 23 0 24 lookup 45 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_45_part_4 : piece 23 0 24 lookup 45 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_45 : rowCheck 23 0 24 lookup 45=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_45_part_0 row_45_part_1 row_45_part_2 row_45_part_3 row_45_part_4
private theorem row_46_part_0 : piece 23 0 24 lookup 46 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_46_part_1 : piece 23 0 24 lookup 46 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_46_part_2 : piece 23 0 24 lookup 46 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_46_part_3 : piece 23 0 24 lookup 46 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_46_part_4 : piece 23 0 24 lookup 46 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_46 : rowCheck 23 0 24 lookup 46=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_46_part_0 row_46_part_1 row_46_part_2 row_46_part_3 row_46_part_4
private theorem row_47_part_0 : piece 23 0 24 lookup 47 [0,1,2]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_47_part_1 : piece 23 0 24 lookup 47 [3,4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_47_part_2 : piece 23 0 24 lookup 47 [6,7,8]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_47_part_3 : piece 23 0 24 lookup 47 [9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem row_47_part_4 : piece 23 0 24 lookup 47 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_47 : rowCheck 23 0 24 lookup 47=true :=
  join_thirteen (d := 23) (ε := 0) (M := 24) (by decide) row_47_part_0 row_47_part_1 row_47_part_2 row_47_part_3 row_47_part_4

end HiddenDegree.Enumeration.Projected.CapTwentyFour
