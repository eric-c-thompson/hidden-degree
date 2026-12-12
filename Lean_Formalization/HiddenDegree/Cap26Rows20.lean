import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_20_0 : piece 25 0 26 lookup 20 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_20_1 : piece 25 0 26 lookup 20 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_20_2 : piece 25 0 26 lookup 20 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_20_3 : piece 25 0 26 lookup 20 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_20 : rowCheck 25 0 26 lookup 20=true :=
  join26 group_20_0 group_20_1 group_20_2 group_20_3
private theorem group_21_0 : piece 25 0 26 lookup 21 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_21_1 : piece 25 0 26 lookup 21 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_21_2 : piece 25 0 26 lookup 21 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_21_3 : piece 25 0 26 lookup 21 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_21 : rowCheck 25 0 26 lookup 21=true :=
  join26 group_21_0 group_21_1 group_21_2 group_21_3
private theorem group_22_0 : piece 25 0 26 lookup 22 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_22_1 : piece 25 0 26 lookup 22 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_22_2 : piece 25 0 26 lookup 22 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_22_3 : piece 25 0 26 lookup 22 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_22 : rowCheck 25 0 26 lookup 22=true :=
  join26 group_22_0 group_22_1 group_22_2 group_22_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
