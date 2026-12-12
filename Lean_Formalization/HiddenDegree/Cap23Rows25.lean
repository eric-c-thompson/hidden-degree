import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_25 : rowCheck 22 1 23 lookup 25=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_26 : rowCheck 22 1 23 lookup 26=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_27 : rowCheck 22 1 23 lookup 27=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_28 : rowCheck 22 1 23 lookup 28=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_29 : rowCheck 22 1 23 lookup 29=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
