import HiddenDegree.Cap22Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyTwo
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_6 : rowCheck 21 0 22 lookup 6=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_7 : rowCheck 21 0 22 lookup 7=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_8 : rowCheck 21 0 22 lookup 8=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_9 : rowCheck 21 0 22 lookup 9=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_10 : rowCheck 21 0 22 lookup 10=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_11 : rowCheck 21 0 22 lookup 11=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyTwo
