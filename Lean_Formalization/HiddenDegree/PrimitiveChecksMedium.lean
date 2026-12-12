import HiddenDegree.PrimitiveSparseTour
namespace HiddenDegree.PrimitiveCertificateTree
open Walk FigureTwo CollapseFamily PolynomialFibers PolynomialBounds PolynomialConsequences
open private degree_congr from HiddenDegree.PolynomialConsequences

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem tree_6 : Checks 6 := checks_of_sparse (by decide +kernel)
theorem tour_6 : TourChecks 6 := tour_of_sparse (by decide +kernel)

theorem tree_7 : Checks 7 := checks_of_sparse (by decide +kernel)
theorem tour_7 : TourChecks 7 := tour_of_sparse (by decide +kernel)

theorem tree_8 : Checks 8 := checks_of_sparse (by decide +kernel)
theorem tour_8 : TourChecks 8 := tour_of_sparse (by decide +kernel)

theorem tree_9 : Checks 9 := checks_of_sparse (by decide +kernel)
theorem tour_9 : TourChecks 9 := tour_of_sparse (by decide +kernel)

theorem tree_10 : Checks 10 := checks_of_sparse (by decide +kernel)
theorem tour_10 : TourChecks 10 := tour_of_sparse (by decide +kernel)

end HiddenDegree.PrimitiveCertificateTree
