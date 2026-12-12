import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_15 : rowCheck 22 1 23 lookup 15=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_16 : rowCheck 22 1 23 lookup 16=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_17 : rowCheck 22 1 23 lookup 17=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_18 : rowCheck 22 1 23 lookup 18=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_19 : rowCheck 22 1 23 lookup 19=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
