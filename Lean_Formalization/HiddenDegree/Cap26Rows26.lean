import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_26_0 : piece 25 0 26 lookup 26 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_26_1 : piece 25 0 26 lookup 26 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_26_2 : piece 25 0 26 lookup 26 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_26_3 : piece 25 0 26 lookup 26 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_26 : rowCheck 25 0 26 lookup 26=true :=
  join26 group_26_0 group_26_1 group_26_2 group_26_3
private theorem group_27_0 : piece 25 0 26 lookup 27 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_27_1 : piece 25 0 26 lookup 27 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_27_2 : piece 25 0 26 lookup 27 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_27_3 : piece 25 0 26 lookup 27 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_27 : rowCheck 25 0 26 lookup 27=true :=
  join26 group_27_0 group_27_1 group_27_2 group_27_3

end HiddenDegree.Enumeration.Projected.CapTwentySix
