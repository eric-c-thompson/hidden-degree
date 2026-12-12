import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_40_0 : piece 25 0 26 lookup 40 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_40_1 : piece 25 0 26 lookup 40 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_40_2 : piece 25 0 26 lookup 40 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_40_3 : piece 25 0 26 lookup 40 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_40 : rowCheck 25 0 26 lookup 40=true :=
  join26 group_40_0 group_40_1 group_40_2 group_40_3
private theorem group_41_0 : piece 25 0 26 lookup 41 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_41_1 : piece 25 0 26 lookup 41 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_41_2 : piece 25 0 26 lookup 41 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_41_3 : piece 25 0 26 lookup 41 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_41 : rowCheck 25 0 26 lookup 41=true :=
  join26 group_41_0 group_41_1 group_41_2 group_41_3

end HiddenDegree.Enumeration.Projected.CapTwentySix
