import HiddenDegree.Cap26Merge

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_43_0_a : piece 25 0 26 lookup 43 [0,1]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_43_0_b : piece 25 0 26 lookup 43 [2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_43_0 : piece 25 0 26 lookup 43 [0,1,2,3]=true :=
  merge_piece group_43_0_a group_43_0_b
private theorem group_43_1_a : piece 25 0 26 lookup 43 [4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_43_1_b : piece 25 0 26 lookup 43 [6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_43_1 : piece 25 0 26 lookup 43 [4,5,6,7]=true :=
  merge_piece group_43_1_a group_43_1_b
private theorem group_43_2_a : piece 25 0 26 lookup 43 [8,9]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_43_2_b : piece 25 0 26 lookup 43 [10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_43_2 : piece 25 0 26 lookup 43 [8,9,10]=true :=
  merge_piece group_43_2_a group_43_2_b
private theorem group_43_3_a : piece 25 0 26 lookup 43 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_43_3_b : piece 25 0 26 lookup 43 [13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_43_3 : piece 25 0 26 lookup 43 [11,12,13]=true :=
  merge_piece group_43_3_a group_43_3_b
theorem row_43 : rowCheck 25 0 26 lookup 43=true :=
  join26 group_43_0 group_43_1 group_43_2 group_43_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
