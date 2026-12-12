import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_45 : rowCheck 22 1 23 lookup 45=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_46 : rowCheck 22 1 23 lookup 46=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_47 : rowCheck 22 1 23 lookup 47=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
