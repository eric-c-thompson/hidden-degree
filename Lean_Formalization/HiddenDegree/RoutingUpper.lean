import HiddenDegree.EulerMultiset
import HiddenDegree.UniformTreeBound
import HiddenDegree.WalkRealization
import HiddenDegree.PolynomialBounds

/-! The constructive upper bound for the minimum polynomial degree in Section 3. -/
namespace HiddenDegree.Routing
open MidpointGraphs PolynomialBounds PolynomialFibers
open scoped Classical
noncomputable section

def tailHeights {X : Finset Nat} {G : SimpleGraph X} {u v : X} : G.Walk u v → List Nat
  | .nil => []
  | .cons (v := b) _ p => b.val :: tailHeights p

def label {X : Finset Nat} : Sym2 X → Nat :=
  Sym2.lift ⟨fun a b => a.val+b.val,fun _ _ => Nat.add_comm ..⟩

theorem end_heights {X : Finset Nat} {G : SimpleGraph X} {u v : X} (p : G.Walk u v) :
    Walk.endpoint u.val (tailHeights p) = v.val := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem lengths {X : Finset Nat} {G : SimpleGraph X} {u v : X} (p : G.Walk u v) :
    Walk.length u.val (tailHeights p) = ((p.edges : Multiset (Sym2 X)).map edgeWeight).sum := by
  induction p with
  | nil => rfl
  | cons adj p ih => simp [tailHeights,Walk.length,ih,edgeWeight]

theorem emissions_iff {X : Finset Nat} {G : SimpleGraph X} {u v : X} (p : G.Walk u v)
    (a : Nat) : a ∈ Walk.emissions 0 u.val (tailHeights p) ↔
      (∃ x ∈ p.support, 2*x.val = a) ∨ (∃ e ∈ p.edges, label e = a) := by
  induction p with
  | nil => simp [Walk.emissions,tailHeights,eq_comm]
  | @cons x y z adj p ih =>
    simp only [tailHeights, Walk.emissions,Nat.zero_add,List.mem_cons,ih,
      SimpleGraph.Walk.support_cons,SimpleGraph.Walk.edges_cons]
    constructor
    · rintro (h | h | ⟨w,hw,he⟩ | ⟨e,he,hl⟩)
      · exact Or.inl ⟨x,by simp,h.symm⟩
      · exact Or.inr ⟨s(x,y),by simp,h.symm⟩
      · exact Or.inl ⟨w,Or.inr hw,he⟩
      · exact Or.inr ⟨e,Or.inr he,hl⟩
    · rintro (⟨w,hw,he⟩ | ⟨e,he,hl⟩)
      · rcases hw with rfl | h
        · exact Or.inl he.symm
        · exact Or.inr (Or.inr (Or.inl ⟨_,h,he⟩))
      · rcases he with rfl | h
        · exact Or.inr (Or.inl hl.symm)
        · exact Or.inr (Or.inr (Or.inr ⟨_,h,hl⟩))

private theorem package_witnesses (A : List Nat) (real : Walk.OddWalkRealizable A)
    (L : List Nat) (sub : ∀ a ∈ L, a ∈ A) :
    ∃ W : Multiset (Sym2 (vertices A)), (∀ e ∈ W, e ∈ (reachableGraph A).edgeSet) ∧
      (W.map edgeWeight).sum = Walk.bill (Walk.witnessCost A) L ∧
      ∀ a ∈ L, (∃ x : vertices A, 2*x.val = a) ∨ ∃ e ∈ W, label e = a := by
  induction L with
  | nil => exact ⟨0,by simp,rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨W,allow,cost,covers⟩ := ih (fun x hx => sub _ (List.mem_cons_of_mem _ hx))
    have ha := sub a List.mem_cons_self
    obtain ⟨x,y,hx,hy,hs,hd⟩ := Walk.witnessCost_attained real ha
    let u : vertices A := ⟨x,mem_vertices.mpr hx⟩
    let v : vertices A := ⟨y,mem_vertices.mpr hy⟩
    by_cases eq : x=y
    · subst y
      have zero : Walk.witnessCost A a = 0 := by simpa [Walk.distance] using hd.symm
      refine ⟨W,allow,by simpa [Walk.bill,zero] using cost,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl ⟨u,by change 2*x = _; omega⟩
      · exact covers b hb
    · let e := s(u,v)
      have adj : (reachableGraph A).Adj u v :=
        ⟨fun h => eq (congrArg Subtype.val h),hs ▸ ha⟩
      refine ⟨e ::ₘ W,?_,?_,?_⟩
      · intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | hw
        · exact adj
        · exact allow _ hw
      · change _ = Walk.witnessCost A a + Walk.bill _ L
        rw [Multiset.map_cons,Multiset.sum_cons,cost]
        exact congrArg (· + _) hd
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inr ⟨e,Multiset.mem_cons_self _ _,hs⟩
        · rcases covers b hb with h | ⟨z,hz,hl⟩
          · exact Or.inl h
          · exact Or.inr ⟨z,Multiset.mem_cons_of_mem hz,hl⟩

theorem covering_tour (A : List Nat) (real : Walk.OddWalkRealizable A) :
    ∃ ks, Walk.OddAdmissible ks ∧ (∀ n, n ∈ Walk.emissions 0 0 ks ↔ n ∈ A) ∧
      Walk.length 0 ks ≤ Walk.independentWitnessCost A + 2*mst (reachableGraph A) := by
  classical
  have zero := ((Walk.root_component_criterion A).mp real).1
  let root : vertices A := ⟨0,mem_vertices.mpr (.refl (by simpa using zero))⟩
  obtain ⟨T,sub,tree,mincost⟩ := mst_attained (reachable_connected zero)
  obtain ⟨W,okW,cost,covers⟩ := package_witnesses A real A.toFinset.toList (by simp)
  obtain ⟨F,hF,p,edges⟩ := EulerMultiset.augmented_circuit sub tree.isConnected root W okW
  have visits (z : vertices A) : z ∈ p.support := by
    have path := (T.reachable_iff_reflTransGen root z).mp (tree.isConnected root z)
    induction path with
    | refl => exact p.start_mem_support
    | @tail x y _ adj _ =>
      have he : s(x,y) ∈ (p.edges : Multiset (Sym2 (vertices A))) := by
        rw [edges]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inr (SimpleGraph.mem_edgeFinset.mpr adj))))
      exact p.snd_mem_support_of_mem_edges he
  refine ⟨tailHeights p,end_heights p,?_,?_⟩
  · intro n
    rw [show 0 = root.val from rfl,emissions_iff]
    constructor
    · rintro (⟨x,_,rfl⟩ | ⟨e,he,rfl⟩)
      · exact (mem_vertices.mp x.property).formal
      · have ok := p.edges_subset_edgeSet he
        induction e using Sym2.ind with
        | _ x y => exact (show (reachableGraph A).Adj x y from ok).2
    · intro hn
      rcases covers n (by simpa using hn) with ⟨x,hx⟩ | ⟨e,he,hl⟩
      · exact Or.inl ⟨x,visits x,hx⟩
      · refine Or.inr ⟨e,?_,hl⟩
        change e ∈ (p.edges : Multiset _)
        rw [edges]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl he)))
  · change Walk.length root.val _ ≤ _
    rw [lengths,edges,Multiset.map_add,Multiset.map_add,Multiset.sum_add,Multiset.sum_add,cost]
    have addCost : ∑ e ∈ F, edgeWeight e ≤ graphWeight T := Finset.sum_le_sum_of_subset hF
    change Walk.independentWitnessCost A + graphWeight T + (∑ e ∈ F, edgeWeight e) ≤ _
    omega

theorem compulsory_degree_bounds {S : Finset Nat} (hr : Realizable S) (hz : 0 ∉ S) :
    let A := normalizedOddLabels S
    Walk.independentWitnessCost A ≤ minimumDegree S hr - 1 ∧
      minimumDegree S hr - 1 ≤ Walk.independentWitnessCost A + 2*mst (reachableGraph A) := by
  let A := normalizedOddLabels S
  obtain ⟨p,hs⟩ := hr
  obtain ⟨old,admOld,labelsOld,_⟩ := odd_polynomial_walk p A (hs.trans (actual_normalized_odd hz).symm)
  obtain ⟨ks,adm,labels,budget⟩ := covering_tour A ⟨old,admOld,labelsOld⟩
  have rep : WalkRealization.Represents S ks := by
    refine ⟨by simpa [hz] using adm,?_⟩
    rw [if_neg hz,Walk.emissions_shift 1 0 ks]
    rw [← actual_normalized_odd hz]
    ext n
    simp only [actualOddLabels,List.mem_toFinset,List.mem_map]
    exact exists_congr (fun a => and_congr_left (fun _ => labels a))
  obtain ⟨q,degree,spec⟩ := WalkRealization.representing_polynomial rep
  have upper := minimumDegree_le (show Realizable S from ⟨p,hs⟩) q spec
  have lower := compulsory_minimumDegree (show Realizable S from ⟨p,hs⟩) hz
  dsimp only
  change Walk.independentWitnessCost A ≤ _ ∧ _ ≤ Walk.independentWitnessCost A + 2*mst (reachableGraph A)
  change 1 + Walk.independentWitnessCost A ≤ _ at lower
  omega

/-- Uniform first-order accuracy of the compulsory-crossing formula for
actual odd polynomial spectra. Both errors use the same threshold for all S. -/
theorem uniform_routing_error (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ r : Nat in Filter.atTop, ∀ (S : Finset Nat) (hr : Realizable S), 0 ∉ S →
      (∀ n ∈ S, n ≤ 2*r+1) →
      let A := normalizedOddLabels S
      (mst (reachableGraph A) : ℝ) ≤ ε*(r : ℝ)^2 ∧
      ((minimumDegree S hr - 1 - Walk.independentWitnessCost A : Nat) : ℝ) ≤ ε*(r : ℝ)^2 := by
  filter_upwards [reachable_tree_uniform_subquadratic (ε/2) (by positivity)] with r small
  intro S hr hz cap
  let A := normalizedOddLabels S
  have labelsCap (a) (ha : a ∈ A) : a ≤ 2*r := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
    have := cap n (Finset.mem_toList.mp hn)
    omega
  obtain ⟨p,hs⟩ := hr
  obtain ⟨ks,adm,supp,_⟩ := odd_polynomial_walk p A (hs.trans (actual_normalized_odd hz).symm)
  have zero := ((Walk.root_component_criterion A).mp ⟨ks,adm,supp⟩).1
  have tree := small A zero labelsCap
  have b := (compulsory_degree_bounds (show Realizable S from ⟨p,hs⟩) hz).2
  change _ ≤ Walk.independentWitnessCost A + 2*mst (reachableGraph A) at b
  have e : minimumDegree S ⟨p,hs⟩ - 1 - Walk.independentWitnessCost A ≤ 2*mst (reachableGraph A) := by omega
  have er : ((minimumDegree S ⟨p,hs⟩ - 1 - Walk.independentWitnessCost A : Nat) : ℝ) ≤
      2*(mst (reachableGraph A) : ℝ) := by exact_mod_cast e
  change (mst (reachableGraph A) : ℝ) ≤ _ ∧ _ ≤ _
  constructor
  · exact tree.trans (by gcongr; linarith)
  · calc _ ≤ 2*(mst (reachableGraph A) : ℝ) := er
         _ ≤ 2*((ε/2)*(r : ℝ)^2) := by gcongr
         _ = _ := by ring

end
end HiddenDegree.Routing
