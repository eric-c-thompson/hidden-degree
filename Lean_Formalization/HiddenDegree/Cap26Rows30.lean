import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_30_0 : piece 25 0 26 lookup 30 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_30_1 : piece 25 0 26 lookup 30 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_30_2 : piece 25 0 26 lookup 30 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_30_3 : piece 25 0 26 lookup 30 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_30 : rowCheck 25 0 26 lookup 30=true :=
  join26 group_30_0 group_30_1 group_30_2 group_30_3
private theorem group_31_0 : piece 25 0 26 lookup 31 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_31_1 : piece 25 0 26 lookup 31 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_31_2 : piece 25 0 26 lookup 31 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_31_3 : piece 25 0 26 lookup 31 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_31 : rowCheck 25 0 26 lookup 31=true :=
  join26 group_31_0 group_31_1 group_31_2 group_31_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
