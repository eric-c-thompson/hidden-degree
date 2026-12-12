import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_0_0 : piece 25 0 26 lookup 0 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_0_1 : piece 25 0 26 lookup 0 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_0_2 : piece 25 0 26 lookup 0 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_0_3 : piece 25 0 26 lookup 0 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_0 : rowCheck 25 0 26 lookup 0=true :=
  join26 group_0_0 group_0_1 group_0_2 group_0_3
private theorem group_1_0 : piece 25 0 26 lookup 1 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_1_1 : piece 25 0 26 lookup 1 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_1_2 : piece 25 0 26 lookup 1 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_1_3 : piece 25 0 26 lookup 1 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_1 : rowCheck 25 0 26 lookup 1=true :=
  join26 group_1_0 group_1_1 group_1_2 group_1_3
private theorem group_2_0 : piece 25 0 26 lookup 2 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_2_1 : piece 25 0 26 lookup 2 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_2_2 : piece 25 0 26 lookup 2 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_2_3 : piece 25 0 26 lookup 2 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_2 : rowCheck 25 0 26 lookup 2=true :=
  join26 group_2_0 group_2_1 group_2_2 group_2_3
private theorem group_3_0 : piece 25 0 26 lookup 3 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_3_1 : piece 25 0 26 lookup 3 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_3_2 : piece 25 0 26 lookup 3 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_3_3 : piece 25 0 26 lookup 3 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_3 : rowCheck 25 0 26 lookup 3=true :=
  join26 group_3_0 group_3_1 group_3_2 group_3_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
