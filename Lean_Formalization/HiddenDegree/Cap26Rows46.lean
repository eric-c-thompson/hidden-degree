import HiddenDegree.Cap26Merge

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_46_0_a : piece 25 0 26 lookup 46 [0,1]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_46_0_b : piece 25 0 26 lookup 46 [2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_46_0 : piece 25 0 26 lookup 46 [0,1,2,3]=true :=
  merge_piece group_46_0_a group_46_0_b
private theorem group_46_1_a : piece 25 0 26 lookup 46 [4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_46_1_b : piece 25 0 26 lookup 46 [6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_46_1 : piece 25 0 26 lookup 46 [4,5,6,7]=true :=
  merge_piece group_46_1_a group_46_1_b
private theorem group_46_2_a : piece 25 0 26 lookup 46 [8,9]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_46_2_b : piece 25 0 26 lookup 46 [10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_46_2 : piece 25 0 26 lookup 46 [8,9,10]=true :=
  merge_piece group_46_2_a group_46_2_b
private theorem group_46_3_a : piece 25 0 26 lookup 46 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_46_3_b : piece 25 0 26 lookup 46 [13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_46_3 : piece 25 0 26 lookup 46 [11,12,13]=true :=
  merge_piece group_46_3_a group_46_3_b
theorem row_46 : rowCheck 25 0 26 lookup 46=true :=
  join26 group_46_0 group_46_1 group_46_2 group_46_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
