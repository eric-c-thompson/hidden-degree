import HiddenDegree.CriticalLevels
import Mathlib.Topology.Connected.TotallyDisconnected

namespace HiddenDegree.ReebFibers
open PolynomialFibers Set
noncomputable section

/-- The subspace topology on each fiber of a nonconstant univariate real
polynomial is discrete. -/
theorem fiber_discrete (p : RealPolynomial) (y : ℝ) :
    DiscreteTopology {x : ℝ // p.val.eval x=y} := by
  letI : Finite {x : ℝ // p.val.eval x=y} := (fiber_finite p y).to_subtype
  infer_instance

/-- The connected component of a point within its fiber is its singleton.
Thus the Reeb equivalence identifies two points precisely when they agree. -/
theorem fiber_component (p : RealPolynomial) (y : ℝ) (x : {t : ℝ // p.val.eval t=y}) :
    connectedComponent x={x} := by
  letI := fiber_discrete p y
  exact connectedComponent_eq_singleton _

theorem same_component_iff (p : RealPolynomial) (y : ℝ)
    (x z : {t : ℝ // p.val.eval t=y}) : z∈connectedComponent x ↔ z.val=x.val := by
  rw [fiber_component,Set.mem_singleton_iff,Subtype.ext_iff]

end
end HiddenDegree.ReebFibers
