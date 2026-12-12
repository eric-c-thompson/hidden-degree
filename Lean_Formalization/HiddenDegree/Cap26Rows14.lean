import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_14_0 : piece 25 0 26 lookup 14 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_14_1 : piece 25 0 26 lookup 14 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_14_2 : piece 25 0 26 lookup 14 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_14_3 : piece 25 0 26 lookup 14 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_14 : rowCheck 25 0 26 lookup 14=true :=
  join26 group_14_0 group_14_1 group_14_2 group_14_3
private theorem group_15_0 : piece 25 0 26 lookup 15 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_15_1 : piece 25 0 26 lookup 15 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_15_2 : piece 25 0 26 lookup 15 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_15_3 : piece 25 0 26 lookup 15 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_15 : rowCheck 25 0 26 lookup 15=true :=
  join26 group_15_0 group_15_1 group_15_2 group_15_3
private theorem group_16_0 : piece 25 0 26 lookup 16 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_16_1 : piece 25 0 26 lookup 16 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_16_2 : piece 25 0 26 lookup 16 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_16_3 : piece 25 0 26 lookup 16 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_16 : rowCheck 25 0 26 lookup 16=true :=
  join26 group_16_0 group_16_1 group_16_2 group_16_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
