import HiddenDegree.OpenCoverTravel
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace HiddenDegree.SubtreeTraversal
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

theorem uses_bridge {x y u v : V} (bridge : G.IsBridge s(x,y)) (p : G.Walk u v)
    (hx : x∈p.support) (hy : y∈p.support) : s(x,y)∈p.edges := by
  classical
  let a := p.takeUntil x hx
  let b := p.takeUntil y hy
  have both := (isBridge_iff_adj_and_forall_walk_mem_edges.mp bridge).2 (a.reverse.append b)
  simp only [Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse] at both
  rcases both with ha | hb
  · have h := p.take_spec hx
    rw [← h,Walk.edges_append,List.mem_append]
    exact Or.inl ha
  · have h := p.take_spec hy
    rw [← h,Walk.edges_append,List.mem_append]
    exact Or.inl hb

def cost [Fintype V] (H : G.Subgraph) (w : Sym2 V → ℕ) : ℕ :=
  ∑ e∈H.edgeSet.toFinset,w e

/-- Inside a connected subtree, the open walk covers exactly its vertices and
edges. The amount saved from the doubled cost is the weight of its simple path. -/
theorem exact_traversal [Fintype V] (acyc : G.IsAcyclic) (H : G.Subgraph)
    (conn : H.coe.Connected) {u v : V} (hu : u∈H.verts) (hv : v∈H.verts) :
    ∃ p q : G.Walk u v, q.IsPath ∧
      (∀ x, x∈p.support ↔ x∈H.verts) ∧ (∀ e, e∈p.edges ↔ e∈H.edgeSet) ∧
      ∀ w : Sym2 V → Nat, ((p.edges : Multiset _).map w).sum +
        ((q.edges : Multiset _).map w).sum=2*cost H w := by
  classical
  let E := H.coe.edgeFinset
  let subU : H.verts := ⟨u,hu⟩
  let subV : H.verts := ⟨v,hv⟩
  have spans (z) : (fromEdgeSet {e | e∈E.val}).Reachable subV z := by
    apply (conn subV z).mono
    intro x y h
    exact ⟨mem_edgeFinset.mpr h,h.ne⟩
  obtain ⟨q,simple,p,visits,_,eq⟩ := OpenCoverTravel.traversal subU subV E.val 0
    (fun _ h => mem_edgeFinset.mp h) (by simp) spans
  let f := H.hom
  let P := p.map f
  let Q := q.map f
  have same (x) : x∈P.support ↔ x∈H.verts := by
    simp only [P, Walk.support_map,List.mem_map]
    constructor
    · rintro ⟨y,_,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,visits _,rfl⟩
  refine ⟨P,Q,Walk.map_isPath_of_injective (SimpleGraph.Subgraph.hom_injective (x := H)) simple,same,?_,?_⟩
  · intro e
    constructor
    · intro he
      rw [show P=p.map f from rfl,Walk.edges_map,List.mem_map] at he
      obtain ⟨d,hd,rfl⟩ := he
      have hed := p.edges_subset_edgeSet hd
      rw [SimpleGraph.Subgraph.edgeSet_coe] at hed
      exact hed
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        have adj : H.Adj x y := he
        have bridge := isAcyclic_iff_forall_adj_isBridge.mp acyc (H.adj_sub adj)
        exact uses_bridge bridge P ((same x).mpr (H.edge_vert adj)) ((same y).mpr (H.edge_vert (H.symm adj)))
  · intro w
    let phi : Sym2 H.verts → Sym2 V := Sym2.map f
    have imageEq : E.image phi = H.edgeSet.toFinset := by
      apply Finset.coe_injective
      simpa [E,phi,f] using H.image_coe_edgeSet_coe
    have bill : (E.val.map (w ∘ phi)).sum=cost H w := by
      change ∑ e∈E,w (phi e)=_
      unfold cost
      rw [← imageEq, Finset.sum_image (Sym2.map.injective (SimpleGraph.Subgraph.hom_injective (x := H))).injOn]
    have b := eq (w ∘ phi)
    simp only [Multiset.map_zero,Multiset.sum_zero,Nat.add_zero,bill] at b
    simpa only [P,Q,Walk.edges_map,← Multiset.map_coe,Multiset.map_map] using b

end
end HiddenDegree.SubtreeTraversal
