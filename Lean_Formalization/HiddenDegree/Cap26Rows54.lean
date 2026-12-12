import HiddenDegree.Cap26Merge

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_54_0_a : piece 25 0 26 lookup 54 [0,1]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_54_0_b : piece 25 0 26 lookup 54 [2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_54_0 : piece 25 0 26 lookup 54 [0,1,2,3]=true :=
  merge_piece group_54_0_a group_54_0_b
private theorem group_54_1_a : piece 25 0 26 lookup 54 [4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_54_1_b : piece 25 0 26 lookup 54 [6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_54_1 : piece 25 0 26 lookup 54 [4,5,6,7]=true :=
  merge_piece group_54_1_a group_54_1_b
private theorem group_54_2_a : piece 25 0 26 lookup 54 [8,9]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_54_2_b : piece 25 0 26 lookup 54 [10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_54_2 : piece 25 0 26 lookup 54 [8,9,10]=true :=
  merge_piece group_54_2_a group_54_2_b
private theorem group_54_3_a : piece 25 0 26 lookup 54 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_54_3_b : piece 25 0 26 lookup 54 [13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_54_3 : piece 25 0 26 lookup 54 [11,12,13]=true :=
  merge_piece group_54_3_a group_54_3_b
theorem row_54 : rowCheck 25 0 26 lookup 54=true :=
  join26 group_54_0 group_54_1 group_54_2 group_54_3

end HiddenDegree.Enumeration.Projected.CapTwentySix
