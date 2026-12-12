import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_5 : rowCheck 22 1 23 lookup 5=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_6 : rowCheck 22 1 23 lookup 6=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_7 : rowCheck 22 1 23 lookup 7=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_8 : rowCheck 22 1 23 lookup 8=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_9 : rowCheck 22 1 23 lookup 9=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
