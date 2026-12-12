import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_40 : rowCheck 22 1 23 lookup 40=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_41 : rowCheck 22 1 23 lookup 41=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_42 : rowCheck 22 1 23 lookup 42=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_43 : rowCheck 22 1 23 lookup 43=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_44 : rowCheck 22 1 23 lookup 44=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
