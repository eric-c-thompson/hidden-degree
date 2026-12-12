import HiddenDegree.PrimitiveSparseTour
namespace HiddenDegree.PrimitiveCertificateTree
open Walk FigureTwo CollapseFamily PolynomialFibers PolynomialBounds PolynomialConsequences
open private degree_congr from HiddenDegree.PolynomialConsequences

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem tree_11 : Checks 11 := checks_of_sparse (by decide +kernel)
theorem tour_11 : TourChecks 11 := tour_of_sparse (by decide +kernel)

end HiddenDegree.PrimitiveCertificateTree
