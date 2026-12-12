import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_4_0 : piece 25 0 26 lookup 4 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_4_1 : piece 25 0 26 lookup 4 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_4_2 : piece 25 0 26 lookup 4 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_4_3 : piece 25 0 26 lookup 4 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_4 : rowCheck 25 0 26 lookup 4=true :=
  join26 group_4_0 group_4_1 group_4_2 group_4_3
private theorem group_5_0 : piece 25 0 26 lookup 5 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_5_1 : piece 25 0 26 lookup 5 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_5_2 : piece 25 0 26 lookup 5 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_5_3 : piece 25 0 26 lookup 5 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_5 : rowCheck 25 0 26 lookup 5=true :=
  join26 group_5_0 group_5_1 group_5_2 group_5_3
private theorem group_6_0 : piece 25 0 26 lookup 6 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_6_1 : piece 25 0 26 lookup 6 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_6_2 : piece 25 0 26 lookup 6 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_6_3 : piece 25 0 26 lookup 6 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_6 : rowCheck 25 0 26 lookup 6=true :=
  join26 group_6_0 group_6_1 group_6_2 group_6_3
private theorem group_7_0 : piece 25 0 26 lookup 7 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_7_1 : piece 25 0 26 lookup 7 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_7_2 : piece 25 0 26 lookup 7 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_7_3 : piece 25 0 26 lookup 7 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_7 : rowCheck 25 0 26 lookup 7=true :=
  join26 group_7_0 group_7_1 group_7_2 group_7_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
