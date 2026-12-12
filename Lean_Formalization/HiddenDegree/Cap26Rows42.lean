import HiddenDegree.Cap26Merge

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem group_42_0_a : piece 25 0 26 lookup 42 [0,1]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_42_0_b : piece 25 0 26 lookup 42 [2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_42_0 : piece 25 0 26 lookup 42 [0,1,2,3]=true :=
  merge_piece group_42_0_a group_42_0_b
private theorem group_42_1_a : piece 25 0 26 lookup 42 [4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_42_1_b : piece 25 0 26 lookup 42 [6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_42_1 : piece 25 0 26 lookup 42 [4,5,6,7]=true :=
  merge_piece group_42_1_a group_42_1_b
private theorem group_42_2_a : piece 25 0 26 lookup 42 [8,9]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_42_2_b : piece 25 0 26 lookup 42 [10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_42_2 : piece 25 0 26 lookup 42 [8,9,10]=true :=
  merge_piece group_42_2_a group_42_2_b
private theorem group_42_3_a : piece 25 0 26 lookup 42 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_42_3_b : piece 25 0 26 lookup 42 [13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem group_42_3 : piece 25 0 26 lookup 42 [11,12,13]=true :=
  merge_piece group_42_3_a group_42_3_b
theorem row_42 : rowCheck 25 0 26 lookup 42=true :=
  join26 group_42_0 group_42_1 group_42_2 group_42_3
end HiddenDegree.Enumeration.Projected.CapTwentySix
