import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_23_0 : piece 25 0 26 lookup 23 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_23_1 : piece 25 0 26 lookup 23 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_23_2 : piece 25 0 26 lookup 23 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_23_3 : piece 25 0 26 lookup 23 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_23 : rowCheck 25 0 26 lookup 23=true :=
  join26 group_23_0 group_23_1 group_23_2 group_23_3
private theorem group_24_0 : piece 25 0 26 lookup 24 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_24_1 : piece 25 0 26 lookup 24 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_24_2 : piece 25 0 26 lookup 24 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_24_3 : piece 25 0 26 lookup 24 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_24 : rowCheck 25 0 26 lookup 24=true :=
  join26 group_24_0 group_24_1 group_24_2 group_24_3
private theorem group_25_0 : piece 25 0 26 lookup 25 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_25_1 : piece 25 0 26 lookup 25 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_25_2 : piece 25 0 26 lookup 25 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_25_3 : piece 25 0 26 lookup 25 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_25 : rowCheck 25 0 26 lookup 25=true :=
  join26 group_25_0 group_25_1 group_25_2 group_25_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
