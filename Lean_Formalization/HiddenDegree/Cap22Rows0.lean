import HiddenDegree.Cap22Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyTwo
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_0 : rowCheck 21 0 22 lookup 0=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_1 : rowCheck 21 0 22 lookup 1=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_2 : rowCheck 21 0 22 lookup 2=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_3 : rowCheck 21 0 22 lookup 3=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_4 : rowCheck 21 0 22 lookup 4=true :=
  Cached.certify_row masks_valid (by decide +kernel)
theorem row_5 : rowCheck 21 0 22 lookup 5=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyTwo
