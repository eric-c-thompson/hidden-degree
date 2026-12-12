import HiddenDegree.TreeBridgeTravel
import HiddenDegree.SubtreeTraversal
import HiddenDegree.WalkToGraphTrace
import HiddenDegree.CompulsoryEntryTravel
import HiddenDegree.PositiveDefect

/-! Appendix A. Minimize the weight of a connected emitting subgraph of a tree. -/
namespace HiddenDegree.SubtreeMinimum
open Walk Routing MidpointGraphs EvenShadow PolynomialFibers PolynomialBounds PolynomialConsequences
open CompulsoryEntryTravel
open scoped Classical
open private weight_edges valid_path from HiddenDegree.EvenShadow
noncomputable section

def root {A : List Nat} (hr : OddWalkRealizable A) : vertices A :=
  ⟨0,mem_vertices.mpr (.refl (by simpa using ((root_component_criterion _).mp hr).1))⟩

def start {A : List Nat} {u : Nat} (hu : Reaches A 0 u) : vertices A :=
  ⟨u,mem_vertices.mpr hu⟩

def Emits {A : List Nat} (H : (reachableGraph A).Subgraph) : Prop :=
  ∀ a, a∈A ↔ (∃ x∈H.verts, 2*x.val=a) ∨ ∃ e∈H.edgeSet, label e=a

def weights {A : List Nat} (hr : OddWalkRealizable A) (x : vertices A) : Set Nat :=
  {n | ∃ H : (reachableGraph A).Subgraph, H.coe.Connected ∧ root hr∈H.verts ∧
    x∈H.verts ∧ Emits H ∧ SubtreeTraversal.cost H edgeWeight=n}

def weight {A : List Nat} (hr : OddWalkRealizable A) (x : vertices A) := sInf (weights hr x)

private theorem walk_subgraph {A : List Nat} (hr : OddWalkRealizable A) {x : vertices A}
    (p : (reachableGraph A).Walk x (root hr))
    (full : ∀ a,a∈emissions 0 x.val (tailHeights p) ↔ a∈A) :
    (∑ e∈p.edges.toFinset, edgeWeight e)∈weights hr x := by
  classical
  refine ⟨p.toSubgraph,p.toSubgraph_connected,p.end_mem_verts_toSubgraph,
    p.start_mem_verts_toSubgraph,?_,?_⟩
  · intro a
    simpa only [p.mem_verts_toSubgraph,p.mem_edges_toSubgraph] using
      ((full a).symm.trans (emissions_iff p a))
  · have eq : p.toSubgraph.edgeSet.toFinset=p.edges.toFinset := by
      ext e
      simp
    unfold SubtreeTraversal.cost
    rw [eq]

theorem attainable {A : List Nat} (hr : OddWalkRealizable A) (x : vertices A) :
    weight hr x ∈ weights hr x := by
  classical
  obtain ⟨path⟩ := reachable_connected (((root_component_criterion _).mp hr).1) x (root hr)
  obtain ⟨xs,done,full⟩ := show OddWalkRealizable A from hr
  obtain ⟨y,closed,last,_,covers⟩ := WalkToGraphTrace.convert (A := A) (root hr) xs
    (fun a ha => (full a).mp ha)
  have eq : y=root hr := Subtype.ext (last.trans done)
  subst y
  let p := path.append closed
  apply Nat.sInf_mem
  refine ⟨_,walk_subgraph hr p ?_⟩
  intro a
  refine ⟨valid_path p a,?_⟩
  intro ha
  have old := (emissions_iff closed a).mp ((covers a).mpr ((full a).mpr ha))
  apply (emissions_iff p a).mpr
  rcases old with ⟨v,hv,rfl⟩ | ⟨e,he,rfl⟩
  · exact Or.inl ⟨v,(SimpleGraph.Walk.mem_support_append_iff ..).mpr (Or.inr hv),rfl⟩
  · exact Or.inr ⟨e,by simp [p,he],rfl⟩

theorem open_identity {A : List Nat} (hr : OddWalkRealizable A) {u : Nat}
    (ru : Reaches A 0 u) (tree : (reachableGraph A).IsTree) :
    sInf (openCosts A u) + originalDistance hr ru = 2*weight hr (start ru) := by
  classical
  let x := start ru
  let z := root hr
  obtain ⟨back,path,bill⟩ := distance_attained tree.isConnected z x
  have backCost : ((back.edges : Multiset (Sym2 (vertices A))).map edgeWeight).sum=originalDistance hr ru :=
    (weight_edges back).symm.trans bill
  obtain ⟨H,conn,hz,hx,full,hw⟩ := attainable hr x
  obtain ⟨p,q,simple,vs,es,cost⟩ := SubtreeTraversal.exact_traversal tree.IsAcyclic H conn hx hz
  have eqPath : q.reverse=back := (tree.existsUnique_path _ _).unique simple.reverse path
  have qc : ((q.edges : Multiset (Sym2 (vertices A))).map edgeWeight).sum=originalDistance hr ru := by
    rw [← eqPath,SimpleGraph.Walk.edges_reverse] at backCost
    simpa using backCost
  have price := cost edgeWeight
  rw [qc,hw] at price
  have witness : Walk.length u (tailHeights p)∈openCosts A u := by
    refine ⟨tailHeights p,end_heights p,?_,rfl⟩
    intro a
    change a∈emissions 0 x.val (tailHeights p) ↔ a∈A
    rw [emissions_iff]
    simpa only [vs,es] using (full a).symm
  have upper := Nat.sInf_le witness
  change sInf (openCosts A u) ≤ Walk.length x.val (tailHeights p) at upper
  rw [lengths] at upper
  obtain ⟨xs,last,supp,chosen⟩ := Nat.sInf_mem (s := openCosts A u) ⟨_,witness⟩
  obtain ⟨y,t,hy,travel,labels⟩ := WalkToGraphTrace.convert (A := A) x xs
    (fun a h => (supp a).mp h)
  have endAt : y=z := Subtype.ext (hy.trans last)
  subst y
  have mem := walk_subgraph hr t (fun a => (labels a).trans (supp a))
  have minimum : weight hr x ≤ _ := Nat.sInf_le mem
  have lower := TreeBridgeTravel.edge_weight_lower tree.IsAcyclic t back edgeWeight
  rw [backCost,← lengths,travel] at lower
  change Walk.length x.val xs = sInf (openCosts A u) at chosen
  change sInf (openCosts A u) + originalDistance hr ru=2*weight hr x
  apply le_antisymm ((Nat.add_le_add_right upper _).trans_eq price)
  rw [← chosen]
  have changeInstance {W : Type} (a b : DecidableEq W) (l : List W) (f : W → ℕ) :
      2*(∑ e∈@List.toFinset W a l,f e)=2*(∑ e∈@List.toFinset W b l,f e) :=
    congrArg (fun dec => 2*(∑ e∈@List.toFinset W dec l,f e)) (Subsingleton.elim a b)
  exact (Nat.mul_le_mul_left 2 minimum).trans
    ((changeInstance _ _ t.edges edgeWeight).le.trans lower)

theorem odd_degree {A : List Nat} (hr : OddWalkRealizable A) (tree : (reachableGraph A).IsTree) :
    minimumDegree _ (odd_spectrum_realizable hr)=1+2*weight hr (root hr) := by
  have rz : Reaches A 0 0 := mem_vertices.mp (root hr).property
  have dist : originalDistance hr rz=0 := Nat.eq_zero_of_le_zero (Nat.sInf_le
    (s := {d | ∃ p : (reachableGraph A).Walk (root hr) (root hr),p.IsPath ∧ pathWeight p=d})
    ⟨.nil,.nil,rfl⟩)
  have eq := open_identity hr rz tree
  rw [dist,Nat.add_zero] at eq
  rw [odd_minimum_degree hr]
  obtain ⟨xs,closed,price,labels⟩ := CollapseComparison.minimum_attained hr
  have witness : Walk.length 0 xs∈openCosts A 0 := ⟨xs,closed,labels,rfl⟩
  have lo := Nat.sInf_le witness
  obtain ⟨ys,ends,full,best⟩ := Nat.sInf_mem (s := openCosts A 0) ⟨_,witness⟩
  have hi : CollapseComparison.minimum A hr≤1+Walk.length 0 ys :=
    Nat.sInf_le (s := CollapseComparison.walkCosts A) ⟨ys,ends,rfl,full⟩
  change sInf (openCosts A 0)=2*weight hr (root hr) at eq
  omega

theorem even_degree {A : List Nat} (hr : OddWalkRealizable A) {u : Nat} (ru : Reaches A 0 u)
    (tree : (reachableGraph A).IsTree) (same : Unchanged A (augmentedSpectrum A u))
    (compulsory : ∀ w,Viable (augmentedSpectrum A u) w → w=u)
    (fresh : ∀ a∈A,2+a≠1+u) :
    minimumDegree _ (augment_accessible hr ru).2 + originalDistance hr ru =
      2+u+2*weight hr (start ru) := by
  rw [minimum_open hr ru same compulsory fresh]
  have h := open_identity hr ru tree
  omega

theorem defect {A : List Nat} (hr : OddWalkRealizable A) {u : Nat} (ru : Reaches A 0 u)
    (tree : (reachableGraph A).IsTree) (same : Unchanged A (augmentedSpectrum A u))
    (compulsory : ∀ w,Viable (augmentedSpectrum A u) w → w=u)
    (fresh : ∀ a∈A,2+a≠1+u) :
    PositiveDefect.defect hr ru = (u:ℤ) - originalDistance hr ru +
      2*((weight hr (start ru):ℤ)-weight hr (root hr)) := by
  have e := even_degree hr ru tree same compulsory fresh
  have o := odd_degree hr tree
  unfold PositiveDefect.defect
  omega

end
end HiddenDegree.SubtreeMinimum
