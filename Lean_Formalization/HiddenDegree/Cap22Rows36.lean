import HiddenDegree.Cap22Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyTwo
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_36 : rowCheck 21 0 22 lookup 36=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_37 : rowCheck 21 0 22 lookup 37=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_38 : rowCheck 21 0 22 lookup 38=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_39 : rowCheck 21 0 22 lookup 39=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyTwo
