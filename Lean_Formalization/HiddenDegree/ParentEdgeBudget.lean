import HiddenDegree.SpanningTrees

/-! A spanning collection charged once at each nonroot height. -/
namespace HiddenDegree.ParentEdgeBudget
open SimpleGraph MidpointGraphs
open scoped Classical
noncomputable section

private theorem closer {V : Type*} {G : SimpleGraph V} (conn : G.Connected)
    {x root : V} (ne : x≠root) : ∃ y, G.Adj x y ∧ G.dist y root < G.dist x root := by
  obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist x root
  cases p with
  | nil => exact (ne rfl).elim
  | cons adj q =>
    refine ⟨_,adj,(G.dist_le q).trans_lt ?_⟩
    rw [← hp]
    simp

theorem spanning {r : ℕ} {X : Finset ℕ} {G : SimpleGraph X} (root : X)
    (conn : G.Connected) (cap : ∀ x∈X,x≤r) :
    ∃ E : Multiset (Sym2 X), (∀ e∈E,e∈G.edgeSet) ∧
      (∀ z, (SimpleGraph.fromEdgeSet {e | e∈E}).Reachable root z) ∧
      (E.map edgeWeight).sum ≤ ∑ x∈(Finset.univ.erase root), max x.val (r-x.val) := by
  classical
  let parent (x : X) := if h : x=root then root else (closer conn h).choose
  have spec (x : X) (h : x≠root) : G.Adj x (parent x) ∧ G.dist (parent x) root<G.dist x root := by
    simpa only [parent,dif_neg h] using (closer conn h).choose_spec
  let vertices := (Finset.univ : Finset X).erase root
  let E := vertices.val.map (fun x => s(x,parent x))
  let T := SimpleGraph.fromEdgeSet {e | e∈E}
  have member {x : X} (hx : x≠root) : s(x,parent x)∈E :=
    Multiset.mem_map.mpr ⟨x,Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩,rfl⟩
  refine ⟨E,?_,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp he
    exact (spec x (Finset.mem_erase.mp hx).1).1
  · intro z
    change T.Reachable root z
    induction hn : G.dist z root using Nat.strong_induction_on generalizing z with
    | h n ih =>
      by_cases eq : z=root
      · subst z
        exact .refl _
      · obtain ⟨edge,lt⟩ := spec z eq
        have step : T.Adj z (parent z) := ⟨member eq,edge.ne⟩
        exact (ih _ (lt.trans_eq hn) (parent z) rfl).trans step.symm.reachable
  · dsimp only [E]
    rw [Multiset.map_map]
    apply Finset.sum_le_sum
    intro x _
    change Walk.distance x.val (parent x).val ≤ max x.val (r-x.val)
    have h := cap (parent x).val (parent x).property
    unfold Walk.distance
    omega

end
end HiddenDegree.ParentEdgeBudget
