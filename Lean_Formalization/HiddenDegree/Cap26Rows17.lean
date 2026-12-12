import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_17_0 : piece 25 0 26 lookup 17 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_17_1 : piece 25 0 26 lookup 17 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_17_2 : piece 25 0 26 lookup 17 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_17_3 : piece 25 0 26 lookup 17 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_17 : rowCheck 25 0 26 lookup 17=true :=
  join26 group_17_0 group_17_1 group_17_2 group_17_3
private theorem group_18_0 : piece 25 0 26 lookup 18 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_18_1 : piece 25 0 26 lookup 18 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_18_2 : piece 25 0 26 lookup 18 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_18_3 : piece 25 0 26 lookup 18 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_18 : rowCheck 25 0 26 lookup 18=true :=
  join26 group_18_0 group_18_1 group_18_2 group_18_3
private theorem group_19_0 : piece 25 0 26 lookup 19 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_19_1 : piece 25 0 26 lookup 19 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_19_2 : piece 25 0 26 lookup 19 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_19_3 : piece 25 0 26 lookup 19 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_19 : rowCheck 25 0 26 lookup 19=true :=
  join26 group_19_0 group_19_1 group_19_2 group_19_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
