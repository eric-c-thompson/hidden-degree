import HiddenDegree.Cap26Merge

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_47_0_a : piece 25 0 26 lookup 47 [0,1]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_47_0_b : piece 25 0 26 lookup 47 [2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_47_0 : piece 25 0 26 lookup 47 [0,1,2,3]=true :=
  merge_piece group_47_0_a group_47_0_b
private theorem group_47_1_a : piece 25 0 26 lookup 47 [4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_47_1_b : piece 25 0 26 lookup 47 [6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_47_1 : piece 25 0 26 lookup 47 [4,5,6,7]=true :=
  merge_piece group_47_1_a group_47_1_b
private theorem group_47_2_a : piece 25 0 26 lookup 47 [8,9]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_47_2_b : piece 25 0 26 lookup 47 [10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_47_2 : piece 25 0 26 lookup 47 [8,9,10]=true :=
  merge_piece group_47_2_a group_47_2_b
private theorem group_47_3_a : piece 25 0 26 lookup 47 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_47_3_b : piece 25 0 26 lookup 47 [13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_47_3 : piece 25 0 26 lookup 47 [11,12,13]=true :=
  merge_piece group_47_3_a group_47_3_b
theorem row_47 : rowCheck 25 0 26 lookup 47=true :=
  join26 group_47_0 group_47_1 group_47_2 group_47_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
