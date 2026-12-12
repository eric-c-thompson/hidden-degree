import HiddenDegree.CapTwentyFive
import HiddenDegree.PolynomialConsequences

namespace HiddenDegree.Enumeration
open PolynomialFibers PolynomialConsequences

/-- The final sentence of Theorem 5.1 uses only one computed upper bound.
This module has no import of the cap-26 tables. -/
theorem counterexample_from_cap25 :
    extremalDegree 25+1<extremalDegree 26 := by
  have upper : extremalDegree 25≤103 := Projected.CapTwentyFive.cap_25.le
  have lower := witness_cap_lower_bounds.2
  omega

end HiddenDegree.Enumeration
