import HiddenDegree.Cap22Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyTwo
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_30 : rowCheck 21 0 22 lookup 30=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_31 : rowCheck 21 0 22 lookup 31=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_32 : rowCheck 21 0 22 lookup 32=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_33 : rowCheck 21 0 22 lookup 33=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_34 : rowCheck 21 0 22 lookup 34=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_35 : rowCheck 21 0 22 lookup 35=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyTwo
