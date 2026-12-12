import HiddenDegree.RoutingUpper
import HiddenDegree.PolynomialConsequences

/-! Exact weighted stars arising from odd progression-free heights. -/
namespace HiddenDegree.ProgressionFreeStars
open MidpointGraphs Walk PolynomialBounds PolynomialFibers
open scoped Classical
noncomputable section

def labels (H : Finset Nat) : List Nat := (insert 0 (H ∪ H.image (2*·))).toList

theorem mem_labels {H : Finset Nat} {n : Nat} :
    n ∈ labels H ↔ n=0 ∨ n∈H ∨ ∃ x∈H, 2*x=n := by simp [labels]

theorem star_vertices {H : Finset Nat} (odd : ∀ x∈H, x%2=1) (x : Nat) :
    Reaches (labels H) 0 x ↔ x=0 ∨ x∈H := by
  have root : Reaches (labels H) 0 0 := .refl (mem_labels.mpr (by simp))
  constructor
  · intro h
    rcases mem_labels.mp h.formal with z | leaf | ⟨k,hk,eq⟩
    · exact Or.inl (by omega)
    · have := odd _ leaf
      omega
    · exact Or.inr ((show k=x by omega) ▸ hk)
  · rintro (rfl | h)
    · exact root
    · have := odd x h
      exact .step root (mem_labels.mpr (Or.inr (Or.inr ⟨x,h,rfl⟩))) (by omega)
        (by simpa using mem_labels.mpr (Or.inr (Or.inl h)))

private theorem spoke {H : Finset Nat} (odd : ∀ x∈H, x%2=1) (free : ThreeAPFree (H : Set Nat))
    {x y : Nat} (hx : x=0 ∨ x∈H) (hy : y=0 ∨ y∈H) (edge : x+y∈labels H) :
    x=y ∨ x=0 ∨ y=0 := by
  rcases hx with rfl | hx
  · simp
  rcases hy with rfl | hy
  · simp
  have ox := odd _ hx
  have oy := odd _ hy
  rcases mem_labels.mp edge with z | h | ⟨m,hm,eq⟩
  · omega
  · have := odd _ h
    omega
  · exact Or.inl (threeAPFree_iff_eq_right.mp free hx hm hy (by omega))

theorem star_adj {H : Finset Nat} (odd : ∀ x∈H, x%2=1) (free : ThreeAPFree (H : Set Nat))
    (x y : vertices (labels H)) : (reachableGraph (labels H)).Adj x y ↔
      x≠y ∧ (x.val=0 ∨ y.val=0) := by
  have hx := (star_vertices odd _).mp (mem_vertices.mp x.property)
  have hy := (star_vertices odd _).mp (mem_vertices.mp y.property)
  constructor
  · rintro ⟨ne,e⟩
    exact ⟨ne,(spoke odd free hx hy e).resolve_left (fun h => ne (Subtype.ext h))⟩
  · rintro ⟨ne,z⟩
    refine ⟨ne,mem_labels.mpr ?_⟩
    rcases z with h | h <;> simp [h] <;> tauto

private def tour (L : List Nat) := L.flatMap (fun h => [h,0])

theorem private_spoke {H : Finset Nat} (odd : ∀ h∈H,h%2=1) {a x y : Nat} (h : a∈H)
    (rx : Reaches (labels H) 0 x) (ry : Reaches (labels H) 0 y) (eq : x+y=a) :
    (x=0 ∧ y=a) ∨ (x=a ∧ y=0) := by
  have oa := odd _ h
  rcases (star_vertices odd _).mp rx with rfl | hx
  · simp_all
  rcases (star_vertices odd _).mp ry with rfl | hy
  · simp_all
  have := odd _ hx
  have := odd _ hy
  omega

private theorem tour_returns (L : List Nat) : endpoint 0 (tour L) = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => exact ih

private theorem tour_cost (L : List Nat) : length 0 (tour L) = 2*L.sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [tour,length,distance,tour] at *; omega

private theorem tour_support (L : List Nat) (n : Nat) :
    n ∈ emissions 0 0 (tour L) ↔ n=0 ∨ n∈L ∨ ∃ x∈L, 2*x=n := by
  induction L with
  | nil => simp [tour,emissions]
  | cons x xs ih =>
    change n ∈ emissions 0 0 (x :: 0 :: tour xs) ↔ _
    simp only [emissions,Nat.zero_add,Nat.mul_zero,Nat.add_zero,List.mem_cons,ih]
    grind

theorem realizable (H : Finset Nat) : OddWalkRealizable (labels H) :=
  ⟨tour H.toList,tour_returns _,fun n => by simpa [mem_labels] using tour_support H.toList n⟩

theorem star_witness_sum {H : Finset Nat} (odd : ∀ x∈H, x%2=1) :
    independentWitnessCost (labels H) = ∑ x ∈ H,x := by
  classical
  have each (x) (hx : x∈H) : witnessCost (labels H) x = x := by
    obtain ⟨u,v,hu,hv,eq,dist⟩ := witnessCost_attained (realizable H) (mem_labels.mpr (Or.inr (Or.inl hx)))
    have ox := odd _ hx
    have us := (star_vertices odd _).mp hu
    have vs := (star_vertices odd _).mp hv
    unfold distance at dist
    rcases us with rfl | uh <;> rcases vs with rfl | vh <;> first | omega | have := odd _ uh; have := odd _ vh; omega
  rw [independentWitnessCost,bill,Finset.sum_map_toList]
  have sub : H ⊆ (labels H).toFinset := fun _ h => List.mem_toFinset.mpr (mem_labels.mpr (Or.inr (Or.inl h)))
  calc _ = ∑ x ∈ H,witnessCost (labels H) x := by
         symm
         apply Finset.sum_subset sub
         intro n hn out
         rcases mem_labels.mp (List.mem_toFinset.mp hn) with rfl | h | ⟨x,hx,rfl⟩
         · exact witnessCost_double ((star_vertices odd 0).mpr (Or.inl rfl))
         · contradiction
         · exact witnessCost_double ((star_vertices odd _).mpr (Or.inr hx))
       _ = _ := Finset.sum_congr rfl each

private def entries (h : Nat) : List Nat → List Nat
  | [] => []
  | k :: ks => (if h=k then 0 else k) :: entries k ks

private theorem entry_of_visit {a h : Nat} (ne : h≠a) (ks : List Nat) (seen : a∈h::ks) :
    a ∈ entries h ks := by
  induction ks generalizing h with
  | nil => simp_all
  | cons k ks ih =>
    rcases List.mem_cons.mp seen with eq | seen
    · exact (ne eq.symm).elim
    by_cases eq : k=a
    · simp [entries,eq,ne]
    · exact List.mem_cons_of_mem _ (ih eq seen)

private theorem length_entries {H : Finset Nat} (odd : ∀ x∈H, x%2=1)
    (free : ThreeAPFree (H : Set Nat)) (h : Nat) (ks : List Nat)
    (reach : Reaches (labels H) 0 h) (valid : ∀ n∈emissions 0 h ks,n∈labels H) :
    length h ks + endpoint h ks = h + 2*(entries h ks).sum := by
  induction ks generalizing h with
  | nil => simp [length,endpoint,entries]
  | cons k ks ih =>
    have rk := walk_vertices_reachable (k::ks) reach valid k (by simp)
    have ht := ih k rk (fun n hn => valid n (by simp [emissions,hn]))
    have edge := valid (h+k) (by simp [emissions])
    have step := spoke odd free ((star_vertices odd _).mp reach) ((star_vertices odd _).mp rk) edge
    simp only [length,endpoint,entries,List.sum_cons,distance]
    rcases step with rfl | rfl | rfl <;> split_ifs <;> omega

theorem star_minimum {H : Finset Nat} (odd : ∀ x∈H, x%2=1) (free : ThreeAPFree (H : Set Nat)) :
    minimumDegree (actualOddLabels (labels H)) (PolynomialConsequences.odd_spectrum_realizable (realizable H)) =
      1 + 2*(∑ x ∈ H,x) := by
  classical
  rw [PolynomialConsequences.odd_minimum_degree (realizable H)]
  apply Nat.le_antisymm
  · have feasible : 1+length 0 (tour H.toList) ∈ CollapseComparison.walkCosts (labels H) :=
      ⟨_,tour_returns _,rfl,fun n => by simpa [mem_labels] using tour_support H.toList n⟩
    have bound := Nat.sInf_le feasible
    simpa [CollapseComparison.minimum,tour_cost] using bound
  · obtain ⟨ks,adm,eq,supp⟩ := CollapseComparison.minimum_attained (realizable H)
    have root := (star_vertices odd 0).mpr (Or.inl rfl)
    have reach := walk_vertices_reachable ks root (fun n => (supp n).mp)
    have pay := length_entries odd free 0 ks root (fun n => (supp n).mp)
    change endpoint 0 ks = 0 at adm
    have sub : H.val ≤ (entries 0 ks : Multiset Nat) := by
      apply (Multiset.le_iff_subset H.nodup).mpr
      intro a ha
      have oa := odd a ha
      have ea := (supp a).mpr (mem_labels.mpr (Or.inr (Or.inl ha)))
      obtain ⟨x,hx,y,hy,he⟩ := emission_representation 0 ks ea
      apply entry_of_visit (by omega : 0≠a) ks
      rcases (star_vertices odd _).mp (reach _ hx) with rfl | xh
      · simpa [← he] using hy
      rcases (star_vertices odd _).mp (reach _ hy) with rfl | yh
      · simpa [← he] using hx
      · have := odd _ xh
        have := odd _ yh
        omega
    obtain ⟨F,hF⟩ := exists_add_of_le sub
    have sums := congrArg Multiset.sum hF
    simp only [Multiset.sum_coe,Multiset.sum_add] at sums
    have hsum : (∑ x ∈ H,x) = H.val.sum := by
      change (H.val.map id).sum = H.val.sum
      rw [Multiset.map_id]
    omega

theorem star_tree_weight {H : Finset Nat} (odd : ∀ x∈H, x%2=1) (free : ThreeAPFree (H : Set Nat)) :
    mst (reachableGraph (labels H)) = ∑ h∈H,h := by
  classical
  let G := reachableGraph (labels H)
  let root : vertices (labels H) := ⟨0,mem_vertices.mpr ((star_vertices odd _).mpr (Or.inl rfl))⟩
  let leaf (h : H) : vertices (labels H) := ⟨h.val,mem_vertices.mpr ((star_vertices odd _).mpr (Or.inr h.property))⟩
  let edge (h : H) := s(root,leaf h)
  have inj : Function.Injective edge := by
    intro a b e
    have h : leaf a = leaf b := Sym2.congr_right.mp e
    exact Subtype.ext (congrArg (fun x : vertices (labels H) => x.val) h)
  obtain ⟨T,sub,tree,weight⟩ := mst_attained (reachable_connected (mem_labels.mpr (Or.inl rfl) : 0∈labels H))
  have incident {x y : vertices (labels H)} (diff : x≠y) (walk : T.Walk x y) : ∃ w,T.Adj x w := by
    cases walk with
    | nil => contradiction
    | cons a _ => exact ⟨_,a⟩
  have spokeT (h : H) : T.Adj root (leaf h) := by
    have oh := odd _ h.property
    have nz : (leaf h).val ≠ 0 := by change h.val ≠ 0; omega
    have diff : leaf h ≠ root := fun e => nz (congrArg Subtype.val e)
    obtain ⟨w,a⟩ := incident diff (tree.isConnected (leaf h) root).some
    have z := ((star_adj odd free _ _).mp (sub a)).2.resolve_left nz
    exact (show w = root from Subtype.ext z) ▸ a.symm
  have eq : T.edgeFinset = H.attach.image edge := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        have a := (star_adj odd free _ _).mp (sub (SimpleGraph.mem_edgeFinset.mp he))
        rcases a.2 with zx | zy
        · have eqx : x=root := Subtype.ext zx
          have mem := ((star_vertices odd _).mp (mem_vertices.mp y.property)).resolve_left
            (fun z => a.1 (Subtype.ext (zx.trans z.symm)))
          exact Finset.mem_image.mpr ⟨⟨y.val,mem⟩,Finset.mem_attach _ _,eqx ▸ rfl⟩
        · have eqy : y=root := Subtype.ext zy
          have mem := ((star_vertices odd _).mp (mem_vertices.mp x.property)).resolve_left
            (fun z => a.1 (Subtype.ext (z.trans zy.symm)))
          exact Finset.mem_image.mpr ⟨⟨x.val,mem⟩,Finset.mem_attach _ _,eqy ▸ Sym2.eq_swap⟩
    · intro he
      obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp he
      exact SimpleGraph.mem_edgeFinset.mpr (spokeT h)
  rw [← weight,graphWeight,eq,Finset.sum_image inj.injOn]
  calc _ = ∑ h∈H.attach,h.val := Finset.sum_congr rfl (fun h _ => by
         change 0-h.val+(h.val-0) = h.val
         omega)
       _ = _ := Finset.sum_attach H id

end
end HiddenDegree.ProgressionFreeStars
