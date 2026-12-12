import HiddenDegree.RowSlice

namespace HiddenDegree.Enumeration.Projected.CapTwentySix
set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxHeartbeats 20000000

noncomputable def block42 : List (List Nat) := slice26% 42 49

end HiddenDegree.Enumeration.Projected.CapTwentySix
