import HiddenDegree.Cap21Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyOne
open PolynomialFibers
open Packed (Has)

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_12 : rowCheck 20 1 21 lookup 12=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_13 : rowCheck 20 1 21 lookup 13=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_14 : rowCheck 20 1 21 lookup 14=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_15 : rowCheck 20 1 21 lookup 15=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_16 : rowCheck 20 1 21 lookup 16=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_17 : rowCheck 20 1 21 lookup 17=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyOne
