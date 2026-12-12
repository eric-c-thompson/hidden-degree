import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_0 : rowCheck 22 1 23 lookup 0=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_1 : rowCheck 22 1 23 lookup 1=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_2 : rowCheck 22 1 23 lookup 2=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_3 : rowCheck 22 1 23 lookup 3=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_4 : rowCheck 22 1 23 lookup 4=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
