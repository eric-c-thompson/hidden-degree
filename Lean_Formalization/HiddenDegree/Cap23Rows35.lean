import HiddenDegree.Cap23Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyThree
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_35 : rowCheck 22 1 23 lookup 35=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_36 : rowCheck 22 1 23 lookup 36=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_37 : rowCheck 22 1 23 lookup 37=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_38 : rowCheck 22 1 23 lookup 38=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_39 : rowCheck 22 1 23 lookup 39=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyThree
