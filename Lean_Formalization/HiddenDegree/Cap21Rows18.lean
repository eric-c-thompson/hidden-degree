import HiddenDegree.Cap21Tables

namespace HiddenDegree.Enumeration.Projected.CapTwentyOne
open PolynomialFibers
open Packed (Has)

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

theorem row_18 : rowCheck 20 1 21 lookup 18=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_19 : rowCheck 20 1 21 lookup 19=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_20 : rowCheck 20 1 21 lookup 20=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_21 : rowCheck 20 1 21 lookup 21=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_22 : rowCheck 20 1 21 lookup 22=true :=
  Cached.certify_row masks_valid (by decide +kernel)

theorem row_23 : rowCheck 20 1 21 lookup 23=true :=
  Cached.certify_row masks_valid (by decide +kernel)

end HiddenDegree.Enumeration.Projected.CapTwentyOne
