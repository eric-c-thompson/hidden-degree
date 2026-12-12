import HiddenDegree.Cap26Assembly

namespace HiddenDegree.Enumeration.Projected.CapTwentySix

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

/-- Convert the row check into the fixed-point predicate before supplying
a concrete bitmap. This avoids conversion on a full row of large literals. -/
private theorem close_row (word : Nat → Nat)
    (row : rowCheck 25 0 26 (fun _ => word) 13=true) :
    closedCheck 25 0 26 word=true := row

private theorem stable_0_a : piece 25 0 26 (fun _ => closed) 13 [0,1]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_0_b : piece 25 0 26 (fun _ => closed) 13 [2,3]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_0 : piece 25 0 26 (fun _ => closed) 13 [0,1,2,3]=true :=
  merge_piece stable_0_a stable_0_b
private theorem stable_1_a : piece 25 0 26 (fun _ => closed) 13 [4,5]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_1_b : piece 25 0 26 (fun _ => closed) 13 [6,7]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_1 : piece 25 0 26 (fun _ => closed) 13 [4,5,6,7]=true :=
  merge_piece stable_1_a stable_1_b
private theorem stable_2_a : piece 25 0 26 (fun _ => closed) 13 [8,9]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_2_b : piece 25 0 26 (fun _ => closed) 13 [10]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_2 : piece 25 0 26 (fun _ => closed) 13 [8,9,10]=true :=
  merge_piece stable_2_a stable_2_b
private theorem stable_3_a : piece 25 0 26 (fun _ => closed) 13 [11,12]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_3_b : piece 25 0 26 (fun _ => closed) 13 [13]=true :=
  Cached.certify_piece masks_valid (by decide +kernel)
private theorem stable_3 : piece 25 0 26 (fun _ => closed) 13 [11,12,13]=true :=
  merge_piece stable_3_a stable_3_b
private theorem stable : closedCheck 25 0 26 closed=true :=
  close_row closed (join26 stable_0 stable_1 stable_2 stable_3)
private theorem contained : ((closed (1-0) ||| lookup 54 (1-0)) == lookup 54 (1-0))=true := by decide +kernel
theorem certificate : upperCheck 25 0 26 54 lookup closed=true :=
  assemble (d := 25) (ε := 0) (M := 26) (b := 54) (look := lookup) (closed := closed) rows stable contained

end HiddenDegree.Enumeration.Projected.CapTwentySix
