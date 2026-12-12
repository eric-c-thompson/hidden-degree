import HiddenDegree.Cap26Lookup

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem merge_piece {look : Nat → Nat → Nat} {n : Nat} {xs ys : List Nat}
    (a : piece 25 0 26 look n xs=true) (b : piece 25 0 26 look n ys=true) :
    piece 25 0 26 look n (xs++ys)=true := by
  unfold piece at *
  rw [List.all_append,a,b]
  rfl

end HiddenDegree.Enumeration.Projected.CapTwentySix
