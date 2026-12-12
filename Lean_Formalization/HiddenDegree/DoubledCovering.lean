import HiddenDegree.ParentEdgeBudget
import HiddenDegree.OpenCoverTravel
import HiddenDegree.RoutingUpper
import HiddenDegree.CollapseComparison

namespace HiddenDegree.DoubledCovering
open Walk MidpointGraphs Routing
open private HiddenDegree.Routing.package_witnesses from HiddenDegree.RoutingUpper
open scoped Classical

/-- From any prescribed reachable entry to height zero, the entry displacement
and the internal travel together fit in the closed doubled-traversal budget. -/
theorem route {r : Nat} {A : List Nat} (hr : OddWalkRealizable A) (cap : ∀ a∈A,a≤2*r)
    {u : Nat} (ru : Reaches A 0 u) :
    let root : vertices A := ⟨0,mem_vertices.mpr (.refl (by
      simpa using ((root_component_criterion A).mp hr).1))⟩
    ∃ xs, endpoint u xs=0 ∧ (∀ a, a∈emissions 0 u xs ↔ a∈A) ∧
      u+Walk.length u xs ≤
        2*((∑ x∈Finset.univ.erase root,max x.val (r-x.val))+independentWitnessCost A) := by
  classical
  let zero := ((root_component_criterion A).mp hr).1
  let root : vertices A := ⟨0,mem_vertices.mpr (.refl (by simpa using zero))⟩
  let start : vertices A := ⟨u,mem_vertices.mpr ru⟩
  have heights (x) (hx : x∈vertices A) : x≤r := by
    have := cap _ (mem_vertices.mp hx).formal
    omega
  obtain ⟨E,allowed,spans,parentBound⟩ :=
    ParentEdgeBudget.spanning root (reachable_connected zero) heights
  obtain ⟨W,witness,cost,covers⟩ := HiddenDegree.Routing.package_witnesses A hr A.toFinset.toList (by simp)
  obtain ⟨q,_,p,visits,uses,saved⟩ := OpenCoverTravel.traversal start root E W allowed witness spans
  refine ⟨tailHeights p,end_heights p,?_,?_⟩
  · intro a
    rw [show u=start.val from rfl,emissions_iff]
    constructor
    · rintro (⟨x,_,rfl⟩ | ⟨e,he,rfl⟩)
      · exact (mem_vertices.mp x.property).formal
      · have h := p.edges_subset_edgeSet he
        induction e using Sym2.ind with
        | _ x y => exact (show (reachableGraph A).Adj x y from h).2
    · intro ha
      rcases covers a (by simpa using ha) with ⟨x,hx⟩ | ⟨e,he,hl⟩
      · exact Or.inl ⟨x,visits x,hx⟩
      · exact Or.inr ⟨e,uses e he,hl⟩
  · have eq := saved edgeWeight
    rw [← lengths p,← lengths q,cost] at eq
    have dist := CollapseComparison.start_le_cost_end start.val (tailHeights q)
    rw [end_heights] at dist
    change u ≤ Walk.length u (tailHeights q)+0 at dist
    change Walk.length u (tailHeights p)+Walk.length u (tailHeights q) =
      2*((E.map edgeWeight).sum + independentWitnessCost A) at eq
    change u+Walk.length u (tailHeights p) ≤
      2*((∑ x∈Finset.univ.erase root,max x.val (r-x.val))+independentWitnessCost A)
    omega

end HiddenDegree.DoubledCovering
