import HiddenDegree.Cap22Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyTwo
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_12 : rowCheck 21 0 22 lookup 12=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_13 : rowCheck 21 0 22 lookup 13=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_14 : rowCheck 21 0 22 lookup 14=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_15 : rowCheck 21 0 22 lookup 15=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_16 : rowCheck 21 0 22 lookup 16=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_17 : rowCheck 21 0 22 lookup 17=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyTwo
