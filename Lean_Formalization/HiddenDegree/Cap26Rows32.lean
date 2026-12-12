import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_32_0 : piece 25 0 26 lookup 32 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_32_1 : piece 25 0 26 lookup 32 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_32_2 : piece 25 0 26 lookup 32 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_32_3 : piece 25 0 26 lookup 32 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_32 : rowCheck 25 0 26 lookup 32=true :=
  join26 group_32_0 group_32_1 group_32_2 group_32_3
private theorem group_33_0 : piece 25 0 26 lookup 33 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_33_1 : piece 25 0 26 lookup 33 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_33_2 : piece 25 0 26 lookup 33 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_33_3 : piece 25 0 26 lookup 33 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_33 : rowCheck 25 0 26 lookup 33=true :=
  join26 group_33_0 group_33_1 group_33_2 group_33_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
