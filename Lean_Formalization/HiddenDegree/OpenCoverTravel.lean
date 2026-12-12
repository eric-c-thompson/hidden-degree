import HiddenDegree.DoubledTraversal
import HiddenDegree.MidpointGraphs

/-! Accounting for the one crossing saved on each edge of the initial path. -/
namespace HiddenDegree.OpenCoverTravel
open SimpleGraph
open scoped Classical

theorem traversal {V : Type*} {G : SimpleGraph V} (u root : V) (E W : Multiset (Sym2 V))
    (allowed : ∀ e∈E,e∈G.edgeSet) (witness : ∀ e∈W,e∈G.edgeSet)
    (spans : ∀ z, (SimpleGraph.fromEdgeSet {e | e∈E}).Reachable root z) :
    ∃ q : G.Walk u root, q.IsPath ∧ ∃ p : G.Walk u root,
      (∀ z, z∈p.support) ∧ (∀ e∈W,e∈p.edges) ∧
      ∀ w : Sym2 V → ℕ,
        ((p.edges : Multiset _).map w).sum + ((q.edges : Multiset _).map w).sum =
          2*((E.map w).sum+(W.map w).sum) := by
  classical
  let T := SimpleGraph.fromEdgeSet {e | e∈E}
  have sub : T ≤ G := fun _ _ h => allowed _ h.1
  obtain ⟨path,hp⟩ := (spans u).symm.exists_isPath
  let q := path.mapLe sub
  have edgeEq : q.edges = path.edges := by
    simp [q,Walk.mapLe,Walk.edges_map,SimpleGraph.Hom.coe_ofLE]
  have used : (q.edges : Multiset _) ≤ E := by
    rw [edgeEq]
    apply (Multiset.le_iff_subset (s := (path.edges : Multiset (Sym2 V))) hp.isTrail.edges_nodup).mpr
    intro e he
    have ok := path.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ x y => exact (show T.Adj x y from ok).1
  obtain ⟨D,decomp⟩ := exists_add_of_le used
  have allowD (e) (h : e∈D) : e∈G.edgeSet :=
    allowed _ (decomp ▸ Multiset.mem_add.mpr (Or.inr h))
  have joined : (q.edges : Multiset _) + (D+W) = E+W := by rw [decomp,add_assoc]
  obtain ⟨p,travel⟩ := DoubledTraversal.cover q (D+W)
    (fun e h => (Multiset.mem_add.mp h).elim (allowD e) (witness e)) (fun z => by
      rw [joined]
      apply ((spans u).symm.trans (spans z)).mono
      intro x y h
      exact ⟨Multiset.mem_add.mpr (Or.inl h.1),h.2⟩)
  have allEdges : E+W ≤ (p.edges : Multiset _) := by
    rw [travel,joined]
    exact le_add_of_nonneg_right (Multiset.zero_le _)
  refine ⟨q,hp.mapLe sub,p,?_,fun e he => Multiset.mem_of_le allEdges (Multiset.mem_add.mpr (Or.inr he)),?_⟩
  · intro z
    have chain := (T.reachable_iff_reflTransGen root z).mp (spans z)
    induction chain with
    | refl => exact p.end_mem_support
    | @tail x y _ adj _ =>
      apply p.snd_mem_support_of_mem_edges
      exact Multiset.mem_of_le allEdges (Multiset.mem_add.mpr (Or.inl adj.1))
  · intro w
    rw [travel,decomp]
    simp only [Multiset.map_add,Multiset.sum_add]
    omega

end HiddenDegree.OpenCoverTravel
