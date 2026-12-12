import HiddenDegree.PolynomialFibers
import Mathlib.Topology.Connected.TotallyDisconnected
import HiddenDegree.PolynomialTails

namespace HiddenDegree.PolynomialFibers

theorem discrete_fiber (p : RealPolynomial) (y : ℝ) :
    DiscreteTopology {x : ℝ // p.val.eval x=y} := by
  letI : Finite {x : ℝ // p.val.eval x=y} := (fiber_finite p y).to_subtype
  infer_instance

theorem fiber_component (p : RealPolynomial) (y : ℝ) (x : {z : ℝ // p.val.eval z=y}) :
    connectedComponent x={x} := by
  letI := discrete_fiber p y
  exact connectedComponent_eq_singleton x

theorem no_fiber_identifications (p : RealPolynomial) (y : ℝ)
    (x z : {a : ℝ // p.val.eval a=y}) : z∈connectedComponent x ↔ z=x := by
  rw [fiber_component,Set.mem_singleton_iff]

end HiddenDegree.PolynomialFibers
