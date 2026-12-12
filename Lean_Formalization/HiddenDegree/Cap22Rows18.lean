import HiddenDegree.Cap22Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyTwo
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_18 : rowCheck 21 0 22 lookup 18=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_19 : rowCheck 21 0 22 lookup 19=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_20 : rowCheck 21 0 22 lookup 20=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_21 : rowCheck 21 0 22 lookup 21=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_22 : rowCheck 21 0 22 lookup 22=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_23 : rowCheck 21 0 22 lookup 23=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyTwo
