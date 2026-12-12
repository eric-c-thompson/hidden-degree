import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_36_0 : piece 25 0 26 lookup 36 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_36_1 : piece 25 0 26 lookup 36 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_36_2 : piece 25 0 26 lookup 36 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_36_3 : piece 25 0 26 lookup 36 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_36 : rowCheck 25 0 26 lookup 36=true :=
  join26 group_36_0 group_36_1 group_36_2 group_36_3
private theorem group_37_0 : piece 25 0 26 lookup 37 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_37_1 : piece 25 0 26 lookup 37 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_37_2 : piece 25 0 26 lookup 37 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_37_3 : piece 25 0 26 lookup 37 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_37 : rowCheck 25 0 26 lookup 37=true :=
  join26 group_37_0 group_37_1 group_37_2 group_37_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
