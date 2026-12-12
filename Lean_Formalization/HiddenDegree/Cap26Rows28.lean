import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_28_0 : piece 25 0 26 lookup 28 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_28_1 : piece 25 0 26 lookup 28 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_28_2 : piece 25 0 26 lookup 28 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_28_3 : piece 25 0 26 lookup 28 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_28 : rowCheck 25 0 26 lookup 28=true :=
  join26 group_28_0 group_28_1 group_28_2 group_28_3
private theorem group_29_0 : piece 25 0 26 lookup 29 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_29_1 : piece 25 0 26 lookup 29 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_29_2 : piece 25 0 26 lookup 29 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_29_3 : piece 25 0 26 lookup 29 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_29 : rowCheck 25 0 26 lookup 29=true :=
  join26 group_29_0 group_29_1 group_29_2 group_29_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
