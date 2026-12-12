import HiddenDegree.Cap21Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyOne
open PolynomialFibers
open Packed (Has)

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_24 : rowCheck 20 1 21 lookup 24=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_25 : rowCheck 20 1 21 lookup 25=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_26 : rowCheck 20 1 21 lookup 26=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_27 : rowCheck 20 1 21 lookup 27=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_28 : rowCheck 20 1 21 lookup 28=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_29 : rowCheck 20 1 21 lookup 29=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyOne
