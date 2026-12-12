import HiddenDegree.Cap22Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyTwo
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_24 : rowCheck 21 0 22 lookup 24=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_25 : rowCheck 21 0 22 lookup 25=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_26 : rowCheck 21 0 22 lookup 26=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_27 : rowCheck 21 0 22 lookup 27=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_28 : rowCheck 21 0 22 lookup 28=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_29 : rowCheck 21 0 22 lookup 29=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyTwo
