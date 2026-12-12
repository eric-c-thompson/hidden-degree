import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_30 : rowCheck 22 1 23 lookup 30=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_31 : rowCheck 22 1 23 lookup 31=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_32 : rowCheck 22 1 23 lookup 32=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_33 : rowCheck 22 1 23 lookup 33=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_34 : rowCheck 22 1 23 lookup 34=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
