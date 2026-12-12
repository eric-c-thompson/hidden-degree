import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_10 : rowCheck 22 1 23 lookup 10=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_11 : rowCheck 22 1 23 lookup 11=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_12 : rowCheck 22 1 23 lookup 12=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_13 : rowCheck 22 1 23 lookup 13=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_14 : rowCheck 22 1 23 lookup 14=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
