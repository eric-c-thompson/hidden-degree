import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_12_0 : piece 25 0 26 lookup 12 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_12_1 : piece 25 0 26 lookup 12 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_12_2 : piece 25 0 26 lookup 12 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_12_3 : piece 25 0 26 lookup 12 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_12 : rowCheck 25 0 26 lookup 12=true :=
  join26 group_12_0 group_12_1 group_12_2 group_12_3
private theorem group_13_0 : piece 25 0 26 lookup 13 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_13_1 : piece 25 0 26 lookup 13 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_13_2 : piece 25 0 26 lookup 13 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_13_3 : piece 25 0 26 lookup 13 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_13 : rowCheck 25 0 26 lookup 13=true :=
  join26 group_13_0 group_13_1 group_13_2 group_13_3

end HiddenDegree.Enumeration.Projected.CapTwentySix
