import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_34_0 : piece 25 0 26 lookup 34 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_34_1 : piece 25 0 26 lookup 34 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_34_2 : piece 25 0 26 lookup 34 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_34_3 : piece 25 0 26 lookup 34 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_34 : rowCheck 25 0 26 lookup 34=true :=
  join26 group_34_0 group_34_1 group_34_2 group_34_3
private theorem group_35_0 : piece 25 0 26 lookup 35 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_35_1 : piece 25 0 26 lookup 35 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_35_2 : piece 25 0 26 lookup 35 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_35_3 : piece 25 0 26 lookup 35 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_35 : rowCheck 25 0 26 lookup 35=true :=
  join26 group_35_0 group_35_1 group_35_2 group_35_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
