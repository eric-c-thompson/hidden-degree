import HiddenDegree.Walk
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Independence, induced paths, and the graph on the reachable heights. -/
namespace HiddenDegree.MidpointGraphs
open Finset SimpleGraph
noncomputable section

def MidpointClosed {X : Finset Nat} (G : SimpleGraph X) : Prop :=
  ∀ x y z : X, x ≠ z → x.val + z.val = 2*y.val → G.Adj x z

theorem independent_progression_free {X : Finset Nat} {G : SimpleGraph X}
    (closed : MidpointClosed G) {s : Finset X} (hi : G.IsIndepSet s) :
    ThreeAPFree ((s.image Subtype.val : Finset Nat) : Set Nat) := by
  apply threeAPFree_iff_eq_right.mpr
  intro a ha b hb c hc eq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hc
  by_contra ne
  have uw : u ≠ w := fun h => ne (congrArg Subtype.val h)
  exact hi hu hw uw (closed u v w uw (by omega))

theorem indepNum_le_roth {r : Nat} {X : Finset Nat} (cap : ∀ x ∈ X, x ≤ r)
    (G : SimpleGraph X) (closed : MidpointClosed G) : G.indepNum ≤ rothNumberNat (r+1) := by
  classical
  obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
  apply (independent_progression_free closed hs.isIndepSet).le_rothNumberNat
    (s.image Subtype.val) _ _
  · intro n hn
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hn
    exact Nat.lt_succ_of_le (cap x x.property)
  · rw [Finset.card_image_of_injective _ Subtype.val_injective,hs.card_eq]

/-- A simple path with no edges between nonconsecutive positions. -/
def InducedPath {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ i j : Fin (p.length+1), G.Adj (p.getVert i) (p.getVert j) →
    i.val+1=j.val ∨ j.val+1=i.val

theorem induced_path_vertices {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : InducedPath p) : p.length+1 ≤ 2*G.indepNum := by
  classical
  let f (i : Fin (p.length+1)) := p.getVert i
  have inj : Function.Injective f := fun i j e =>
    Fin.ext (hp.1.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e)
  let ev := Finset.univ.filter (fun i : Fin (p.length+1) => i.val % 2 = 0)
  have bound (s : Finset (Fin (p.length+1))) (k : Nat) (same : ∀ i ∈ s, i.val%2=k) :
      s.card ≤ G.indepNum := by
    have independent : G.IsIndepSet (s.image f) := by
      intro x hx y hy _ hadj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      have := hp.2 i j hadj
      have := same i hi
      have := same j hj
      omega
    simpa only [Finset.card_image_of_injective _ inj] using independent.card_le_indepNum
  have h₀ := bound ev 0 (fun i hi => (Finset.mem_filter.mp hi).2)
  have h₁ := bound (Finset.univ \ ev) 1 (by
    intro i hi
    have h := (Finset.mem_sdiff.mp hi).2
    simp [ev] at h
    omega)
  have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ev)
  simp only [Finset.card_univ,Fintype.card_fin] at split
  omega

theorem shortest_is_induced {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (shortest : p.length = G.dist u v) : InducedPath p := by
  refine ⟨p.isPath_of_length_eq_dist shortest,?_⟩
  intro i j adj
  have skip (a b : Fin (p.length+1)) (ab : G.Adj (p.getVert a) (p.getVert b)) :
      b.val ≤ a.val+1 := by
    have test := G.dist_le ((p.take a).append (ab.toWalk.append (p.drop b)))
    simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.drop_length] at test
    have one : ab.toWalk.length = 1 := rfl
    rw [← shortest,one,inf_eq_left.mpr (Nat.le_of_lt_succ a.isLt)] at test
    omega
  have ne : i.val ≠ j.val := fun e => adj.ne (congrArg p.getVert e)
  have := skip i j adj
  have := skip j i adj.symm
  omega

def pathWeight {X : Finset Nat} {G : SimpleGraph X} {x y : X} : G.Walk x y → Nat
  | .nil => 0
  | .cons (v := z) _ p => Walk.distance x.val z.val + pathWeight p

theorem pathWeight_le {r : Nat} {X : Finset Nat} (cap : ∀ x ∈ X, x ≤ r)
    {G : SimpleGraph X} {x y : X} (p : G.Walk x y) : pathWeight p ≤ p.length*r := by
  induction p with
  | nil => simp [pathWeight]
  | @cons a b c e p ih =>
    have ha := cap a a.property
    have hb := cap b b.property
    have dist : Walk.distance a.val b.val ≤ r := by unfold Walk.distance; omega
    simp only [pathWeight,SimpleGraph.Walk.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem exists_short_path {r : Nat} {X : Finset Nat} (cap : ∀ x ∈ X, x ≤ r)
    {G : SimpleGraph X} (conn : G.Connected) (u v : X) :
    ∃ p : G.Walk u v, InducedPath p ∧ pathWeight p ≤ (2*G.indepNum-1)*r := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist u v
  have ind := shortest_is_induced p hp
  have bound := induced_path_vertices p ind
  exact ⟨p,ind,(pathWeight_le cap p).trans (Nat.mul_le_mul_right r (by omega))⟩

def vertices (A : List Nat) : Finset Nat := by
  classical
  exact (Walk.formalVertices A).toFinset.filter (Walk.Reaches A 0)

theorem mem_vertices {A : List Nat} {n : Nat} : n ∈ vertices A ↔ Walk.Reaches A 0 n := by
  classical
  simp only [vertices,Finset.mem_filter,List.mem_toFinset,Walk.mem_formalVertices]
  exact ⟨And.right,fun h => ⟨h.formal,h⟩⟩

def reachableGraph (A : List Nat) : SimpleGraph (vertices A) where
  Adj x y := x ≠ y ∧ x.val + y.val ∈ A
  symm x y h := ⟨h.1.symm,by simpa [Nat.add_comm] using h.2⟩
  loopless x h := h.1 rfl

theorem reachable_midpoint_closed (A : List Nat) : MidpointClosed (reachableGraph A) := by
  intro x y z ne eq
  exact ⟨ne,eq ▸ (mem_vertices.mp y.property).formal⟩

theorem reachable_connected {A : List Nat} (zero : 0 ∈ A) : (reachableGraph A).Connected := by
  let root : vertices A := ⟨0,mem_vertices.mpr (.refl (by simpa using zero))⟩
  apply ((reachableGraph A).connected_iff_exists_forall_reachable).mpr
  refine ⟨root,?_⟩
  rintro ⟨x,hx⟩
  have h := mem_vertices.mp hx
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @step a b path hb ne edge ih =>
    have adj : (reachableGraph A).Adj ⟨a,mem_vertices.mpr path⟩ ⟨b,hx⟩ :=
      ⟨fun e => ne (congrArg Subtype.val e),edge⟩
    exact (ih (mem_vertices.mpr path)).trans adj.reachable

end
end HiddenDegree.MidpointGraphs
