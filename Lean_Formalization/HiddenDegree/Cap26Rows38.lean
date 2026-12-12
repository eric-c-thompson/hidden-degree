import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_38_0 : piece 25 0 26 lookup 38 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_38_1 : piece 25 0 26 lookup 38 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_38_2 : piece 25 0 26 lookup 38 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_38_3 : piece 25 0 26 lookup 38 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_38 : rowCheck 25 0 26 lookup 38=true :=
  join26 group_38_0 group_38_1 group_38_2 group_38_3
private theorem group_39_0 : piece 25 0 26 lookup 39 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_39_1 : piece 25 0 26 lookup 39 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_39_2 : piece 25 0 26 lookup 39 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_39_3 : piece 25 0 26 lookup 39 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_39 : rowCheck 25 0 26 lookup 39=true :=
  join26 group_39_0 group_39_1 group_39_2 group_39_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
