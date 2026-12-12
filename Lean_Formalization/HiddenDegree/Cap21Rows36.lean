import HiddenDegree.Cap21Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyOne
open PolynomialFibers
open Packed (Has)

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_36 : rowCheck 20 1 21 lookup 36=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_37 : rowCheck 20 1 21 lookup 37=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_38 : rowCheck 20 1 21 lookup 38=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyOne
