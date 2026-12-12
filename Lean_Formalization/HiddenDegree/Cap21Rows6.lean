import HiddenDegree.Cap21Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyOne
open PolynomialFibers
open Packed (Has)

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_6 : rowCheck 20 1 21 lookup 6=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_7 : rowCheck 20 1 21 lookup 7=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_8 : rowCheck 20 1 21 lookup 8=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_9 : rowCheck 20 1 21 lookup 9=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_10 : rowCheck 20 1 21 lookup 10=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_11 : rowCheck 20 1 21 lookup 11=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyOne
