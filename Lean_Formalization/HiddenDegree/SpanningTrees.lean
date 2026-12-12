import HiddenDegree.MidpointGraphs
import HiddenDegree.IncreasingPaths
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Minimum spanning-tree weight for graphs on bounded integer heights. -/
namespace HiddenDegree.MidpointGraphs
open Finset SimpleGraph
open scoped Classical
noncomputable section

def edgeWeight {X : Finset Nat} : Sym2 X → Nat :=
  Sym2.lift ⟨fun x y => HiddenDegree.Walk.distance x.val y.val, fun _ _ => Nat.add_comm _ _⟩

def graphWeight {X : Finset Nat} (G : SimpleGraph X) : Nat := by
  classical
  exact ∑ e ∈ G.edgeFinset, edgeWeight e

def mst {X : Finset Nat} (G : SimpleGraph X) : Nat :=
  sInf {n | ∃ T ≤ G, T.IsTree ∧ graphWeight T = n}

theorem mst_attained {X : Finset Nat} {G : SimpleGraph X} (conn : G.Connected) :
    ∃ T ≤ G, T.IsTree ∧ graphWeight T = mst G := by
  obtain ⟨T,hT,tree⟩ := conn.exists_isTree_le
  exact Nat.sInf_mem (s := {n | ∃ S ≤ G, S.IsTree ∧ graphWeight S = n})
    ⟨_,T,hT,tree,rfl⟩

private def links {V : Type*} [DecidableEq V] : List V → Finset (Sym2 V)
  | [] | [_] => ∅
  | a :: b :: bs => insert s(a,b) (links (b :: bs))

private theorem links_allowed {X : Finset Nat} (G : SimpleGraph X) {l : List X}
    (hl : l.IsChain (fun x y => x < y ∧ G.Adj x y)) :
    ↑(links l) ⊆ G.edgeSet := by
  induction l with
  | nil => simp [links]
  | cons a l ih =>
    cases l with
    | nil => simp [links]
    | cons b bs =>
      obtain ⟨hab,tail⟩ := List.isChain_cons_cons.mp hl
      intro e he
      rcases Finset.mem_insert.mp he with rfl | old
      · exact hab.2
      · exact ih tail old

private theorem insert_cost {V : Type*} [DecidableEq V] (w : V → Nat) (e : V) (s : Finset V) :
    ∑ z ∈ insert e s, w z ≤ w e + ∑ z ∈ s, w z := by
  by_cases h : e ∈ s
  · simp [Finset.insert_eq_of_mem h]
  · simp [Finset.sum_insert h]

private theorem links_cost_aux {r : Nat} {X : Finset Nat} (cap : ∀ x ∈ X, x ≤ r)
    (G : SimpleGraph X) (a : X) (l : List X)
    (hl : (a :: l).IsChain (fun x y => x < y ∧ G.Adj x y)) :
    (∑ e ∈ links (a :: l), edgeWeight e) + a.val ≤ r := by
  induction l generalizing a with
  | nil => simpa [links] using cap a a.property
  | cons b bs ih =>
    obtain ⟨hab,ht⟩ := List.isChain_cons_cons.mp hl
    have rest := ih b ht
    have ins := insert_cost edgeWeight s(a,b) (links (b :: bs))
    have ord : a.val < b.val := hab.1
    change (∑ e ∈ insert s(a,b) (links (b :: bs)), edgeWeight e) + a.val ≤ r
    change _ ≤ (a.val-b.val+(b.val-a.val)) + _ at ins
    omega

private theorem chain_reaches {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {a : V} {l : List V} (inside : ↑(links (a :: l)) ⊆ H.edgeSet) :
    ∀ x ∈ a :: l, H.Reachable a x := by
  induction l generalizing a with
  | nil => simp
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .refl _
    have ab : H.Adj a b := inside (Finset.mem_insert_self _ _)
    exact ab.reachable.trans (ih (fun _ h => inside (Finset.mem_insert_of_mem h)) x hx)

private def ofEdges {V : Type*} (E : Finset (Sym2 V)) := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

private theorem ofEdges_mono {V : Type*} {E F : Finset (Sym2 V)} (sub : E ⊆ F) :
    ofEdges E ≤ ofEdges F := fun _ _ h => ⟨sub h.1,h.2⟩

/-- Join components by crossing the boundary of the root component. Each new edge
makes at least one previously unreachable representative reachable. -/
private theorem augment {r : Nat} {X : Finset Nat} (cap : ∀ x ∈ X, x ≤ r)
    {G : SimpleGraph X} (conn : G.Connected) (root : X) (R : Finset X)
    (E : Finset (Sym2 X)) (allowed : (E : Set (Sym2 X)) ⊆ G.edgeSet)
    (cover : ∀ x, ∃ z ∈ R, (ofEdges E).Reachable x z) :
    mst G ≤ (∑ e ∈ E, edgeWeight e) +
      (R.filter (fun z => ¬(ofEdges E).Reachable root z)).card*r := by
  classical
  let missing (F : Finset (Sym2 X)) := R.filter (fun z => ¬(ofEdges F).Reachable root z)
  change mst G ≤ _ + (missing E).card*r
  generalize hsize : (missing E).card = n
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases full : ∀ z, (ofEdges E).Reachable root z
    · have connected := ((ofEdges E).connected_iff_exists_forall_reachable).mpr ⟨root,full⟩
      obtain ⟨T,sub,tree⟩ := connected.exists_isTree_le
      have leG : T ≤ G := fun a b ab => allowed (sub ab).1
      have best : mst G ≤ graphWeight T := Nat.sInf_le ⟨T,leG,tree,rfl⟩
      have inc : T.edgeFinset ⊆ E := by
        intro e he
        induction e using Sym2.ind with
        | _ a b => exact (sub (SimpleGraph.mem_edgeFinset.mp he)).1
      exact best.trans ((Finset.sum_le_sum_of_subset inc).trans (Nat.le_add_right _ _))
    · have boundary : ∃ x y, (ofEdges E).Reachable root x ∧ G.Adj x y ∧
            ¬(ofEdges E).Reachable root y := by
        by_contra! none
        apply full
        intro z
        have walk := (G.reachable_iff_reflTransGen root z).mp (conn root z)
        induction walk with
        | refl => exact .refl _
        | tail _ adj reached => exact none _ _ reached adj
      obtain ⟨x,y,rx,xy,ry⟩ := boundary
      let F := insert s(x,y) E
      have incl : E ⊆ F := Finset.subset_insert _ _
      have added : (ofEdges F).Adj x y := ⟨Finset.mem_insert_self _ _,xy.ne⟩
      have ry' := (rx.mono (ofEdges_mono incl)).trans added.reachable
      obtain ⟨z,hz,yz⟩ := cover y
      have zm : z ∈ missing E :=
        Finset.mem_filter.mpr ⟨hz,fun rz => ry (rz.trans yz.symm)⟩
      have zn : z ∉ missing F := fun h =>
        (Finset.mem_filter.mp h).2 (ry'.trans (yz.mono (ofEdges_mono incl)))
      have sm : missing F ⊂ missing E := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
          fun rw => (Finset.mem_filter.mp hw).2 (rw.mono (ofEdges_mono incl))⟩,
         fun eq => zn (eq ▸ zm)⟩
      have lt := Finset.card_lt_card sm
      have subF : (F : Set (Sym2 X)) ⊆ G.edgeSet := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | old
        · exact xy
        · exact allowed old
      have bound := ih _ (lt.trans_le hsize.le) F subF (fun a => by
        obtain ⟨b,hb,ab⟩ := cover a
        exact ⟨b,hb,ab.mono (ofEdges_mono incl)⟩) rfl
      have cost := insert_cost edgeWeight s(x,y) E
      have step : edgeWeight s(x,y) ≤ r := by
        have := cap x x.property
        have := cap y y.property
        change x.val-y.val+(y.val-x.val) ≤ r
        omega
      have mult := Nat.mul_le_mul_right r (show (missing F).card+1 ≤ n by omega)
      rw [Nat.add_mul,Nat.one_mul] at mult
      change (∑ e ∈ F, edgeWeight e) ≤ _ at cost
      omega

theorem mst_le {r : Nat} {X : Finset Nat} (cap : ∀ x ∈ X, x ≤ r)
    {G : SimpleGraph X} (conn : G.Connected) : mst G ≤ (2*G.indepNum-1)*r := by
  classical
  obtain ⟨P,chains,partition⟩ := IncreasingPaths.increasing_path_partition G
  let root : X := conn.nonempty.some
  let E := Finset.univ.biUnion (fun i => links (P i))
  have allowed : (E : Set (Sym2 X)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    exact links_allowed G (chains i) hi
  have inside (i) : ↑(links (P i)) ⊆ (ofEdges E).edgeSet := by
    intro e he
    have mem : e ∈ E := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩
    exact SimpleGraph.edgeSet_fromEdgeSet _ ▸ ⟨mem,G.not_isDiag_of_mem_edgeSet (allowed mem)⟩
  let rep (i) := (P i).headD root
  let R := Finset.univ.image rep
  have cover (x) : ∃ z ∈ R, (ofEdges E).Reachable x z := by
    obtain ⟨i,hi,_⟩ := partition x
    refine ⟨rep i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    cases eq : P i with
    | nil => simp [eq] at hi
    | cons a l =>
      have path := chain_reaches (eq ▸ inside i) x (eq ▸ hi)
      simpa [rep,eq] using path.symm
  let missing := R.filter (fun z => ¬(ofEdges E).Reachable root z)
  have fewer : missing.card < R.card := by
    obtain ⟨z,hz,reach⟩ := cover root
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩)
    intro e
    have zm : z ∈ R.filter (fun w => ¬(ofEdges E).Reachable root w) := by rw [e]; exact hz
    exact (Finset.mem_filter.mp zm).2 reach
  have cardR : R.card ≤ G.indepNum := by simpa [R] using Finset.card_image_le (f := rep) (s := Finset.univ)
  have each (i) : ∑ e ∈ links (P i), edgeWeight e ≤ r := by
    cases eq : P i with
    | nil => simp [links]
    | cons a l =>
      have := links_cost_aux cap G a l (eq ▸ chains i)
      omega
  have budget (s : Finset (Fin G.indepNum)) :
      ∑ e ∈ s.biUnion (fun i => links (P i)), edgeWeight e ≤ s.card*r := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.biUnion_insert,Finset.card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul]
      have split := Finset.sum_union_inter (s₁ := links (P i))
        (s₂ := s.biUnion (fun j => links (P j))) (f := edgeWeight)
      have := each i
      omega
  have total : (∑ e ∈ E, edgeWeight e) ≤ G.indepNum*r := by simpa [E] using budget Finset.univ
  have upper := augment cap conn root R E allowed cover
  change mst G ≤ _ + missing.card*r at upper
  have factors : G.indepNum + missing.card ≤ 2*G.indepNum-1 := by omega
  calc mst G ≤ G.indepNum*r + missing.card*r := upper.trans (Nat.add_le_add_right total _)
       _ = (G.indepNum + missing.card)*r := (Nat.add_mul ..).symm
       _ ≤ _ := Nat.mul_le_mul_right _ factors

/-- All four conclusions of the manuscript's midpoint-closed graph lemma. -/
theorem midpoint_closed_graphs {r : Nat} {X : Finset Nat} (cap : ∀ x ∈ X, x ≤ r)
    (G : SimpleGraph X) (closed : MidpointClosed G) :
    G.indepNum ≤ rothNumberNat (r+1) ∧
    (G.Connected → mst G ≤ (2*G.indepNum-1)*r) ∧
    (∀ (u v : X) (p : G.Walk u v), InducedPath p → p.length+1 ≤ 2*G.indepNum) ∧
    (G.Connected → ∀ u v, ∃ p : G.Walk u v,
      InducedPath p ∧ pathWeight p ≤ (2*G.indepNum-1)*r) :=
  ⟨indepNum_le_roth cap G closed, mst_le cap, fun _ _ => induced_path_vertices,
    exists_short_path cap⟩

end
end HiddenDegree.MidpointGraphs
