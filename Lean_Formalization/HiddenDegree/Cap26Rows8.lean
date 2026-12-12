import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_8_0 : piece 25 0 26 lookup 8 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_8_1 : piece 25 0 26 lookup 8 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_8_2 : piece 25 0 26 lookup 8 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_8_3 : piece 25 0 26 lookup 8 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_8 : rowCheck 25 0 26 lookup 8=true :=
  join26 group_8_0 group_8_1 group_8_2 group_8_3
private theorem group_9_0 : piece 25 0 26 lookup 9 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_9_1 : piece 25 0 26 lookup 9 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_9_2 : piece 25 0 26 lookup 9 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_9_3 : piece 25 0 26 lookup 9 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_9 : rowCheck 25 0 26 lookup 9=true :=
  join26 group_9_0 group_9_1 group_9_2 group_9_3
private theorem group_10_0 : piece 25 0 26 lookup 10 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_10_1 : piece 25 0 26 lookup 10 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_10_2 : piece 25 0 26 lookup 10 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_10_3 : piece 25 0 26 lookup 10 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_10 : rowCheck 25 0 26 lookup 10=true :=
  join26 group_10_0 group_10_1 group_10_2 group_10_3
private theorem group_11_0 : piece 25 0 26 lookup 11 [0,1,2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_11_1 : piece 25 0 26 lookup 11 [4,5,6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_11_2 : piece 25 0 26 lookup 11 [8,9,10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_11_3 : piece 25 0 26 lookup 11 [11,12,13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
theorem row_11 : rowCheck 25 0 26 lookup 11=true :=
  join26 group_11_0 group_11_1 group_11_2 group_11_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
