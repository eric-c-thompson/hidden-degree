import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_20 : rowCheck 22 1 23 lookup 20=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_21 : rowCheck 22 1 23 lookup 21=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_22 : rowCheck 22 1 23 lookup 22=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_23 : rowCheck 22 1 23 lookup 23=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_24 : rowCheck 22 1 23 lookup 24=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
