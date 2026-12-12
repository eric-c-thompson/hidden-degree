import HiddenDegree.PrimitiveSparseTour
namespace HiddenDegree.PrimitiveCertificateTree
open Walk FigureTwo CollapseFamily PolynomialFibers PolynomialBounds PolynomialConsequences
open private degree_congr from HiddenDegree.PolynomialConsequences

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem tree_1 : Checks 1 := checks_of_sparse (by decide +kernel)
theorem tour_1 : TourChecks 1 := tour_of_sparse (by decide +kernel)

theorem tree_2 : Checks 2 := checks_of_sparse (by decide +kernel)
theorem tour_2 : TourChecks 2 := tour_of_sparse (by decide +kernel)

theorem tree_3 : Checks 3 := checks_of_sparse (by decide +kernel)
theorem tour_3 : TourChecks 3 := tour_of_sparse (by decide +kernel)

theorem tree_4 : Checks 4 := checks_of_sparse (by decide +kernel)
theorem tour_4 : TourChecks 4 := tour_of_sparse (by decide +kernel)

theorem tree_5 : Checks 5 := checks_of_sparse (by decide +kernel)
theorem tour_5 : TourChecks 5 := tour_of_sparse (by decide +kernel)

end HiddenDegree.PrimitiveCertificateTree
