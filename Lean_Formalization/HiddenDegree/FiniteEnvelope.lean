import HiddenDegree.InaccessibleCharging

/-! Exact optimization over labels at fixed reachable and inaccessible vertex sets. -/
namespace HiddenDegree.FiniteEnvelope
open Walk MidpointGraphs
open scoped Classical
noncomputable section

def sums (X Y : Finset Nat) := (X.product Y).image (fun p => p.1+p.2)
def doubles (X : Finset Nat) := X.image (2*·)
def odds (V : Finset Nat) := (sums V V).filter (fun s => s%2=1)
def envelope (V U : Finset Nat) := doubles V ∪ doubles U ∪ (odds V \ sums V U)

theorem mem_sums {X Y : Finset Nat} {s : Nat} :
    s∈sums X Y ↔ ∃ x∈X,∃ y∈Y,x+y=s := by simp [sums,Finset.mem_image]; grind

def graph (V A : Finset Nat) : SimpleGraph V where
  Adj x y := x≠y ∧ x.val+y.val∈A
  symm x y h := ⟨h.1.symm,by simpa [Nat.add_comm] using h.2⟩
  loopless _ h := h.1 rfl

/-- Realizability, the actual root component, and precisely the prescribed formal heights. -/
def Fits (V U A : Finset Nat) : Prop :=
  OddWalkRealizable A.toList ∧ (∀ x, Reaches A.toList 0 x ↔ x∈V) ∧
  (∀ x, 2*x∈A ↔ x∈V ∨ x∈U)

def Conditions (V U : Finset Nat) : Prop :=
  doubles U ⊆ sums V V ∧ Disjoint (sums V U) (doubles V ∪ doubles U) ∧
  (graph V (envelope V U)).Connected

private theorem mixed {V U A : Finset Nat} (apart : Disjoint V U) (h : Fits V U A) :
    Disjoint A (sums V U) := by
  apply Finset.disjoint_left.mpr
  intro s hs pair
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sums.mp pair
  have reached : Reaches A.toList 0 y := .step ((h.2.1 x).mpr hx)
    (Finset.mem_toList.mpr ((h.2.2 y).mpr (Or.inr hy)))
    (fun e => Finset.disjoint_left.mp apart (e ▸ hx) hy) (Finset.mem_toList.mpr hs)
  exact Finset.disjoint_left.mp apart ((h.2.1 _).mp reached) hy

private theorem represented {V U A : Finset Nat} (h : Fits V U A) : A ⊆ sums V V := by
  intro s hs
  obtain ⟨x,y,hx,hy,eq⟩ := ((root_component_criterion _).mp h.1).2 s (Finset.mem_toList.mpr hs)
  exact mem_sums.mpr ⟨x,(h.2.1 x).mp hx,y,(h.2.1 y).mp hy,eq⟩

theorem subset_envelope {V U A : Finset Nat} (apart : Disjoint V U) (h : Fits V U A) :
    A ⊆ envelope V U := by
  intro s hs
  by_cases odd : s%2=1
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨represented h hs,odd⟩,
      Finset.disjoint_left.mp (mixed apart h) hs⟩)
  · have eq : 2*(s/2)=s := by omega
    have d := (h.2.2 (s/2)).mp (by rwa [eq])
    rcases d with hv | hu
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hv,eq⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hu,eq⟩))

theorem necessary {V U A : Finset Nat} (root : 0∈V) (apart : Disjoint V U) (h : Fits V U A) :
    Conditions V U := by
  have incl : doubles V ∪ doubles U ⊆ A := by
    intro s hs
    rcases Finset.mem_union.mp hs with hv | hu
    · obtain ⟨v,hm,rfl⟩ := Finset.mem_image.mp hv
      exact (h.2.2 _).mpr (Or.inl hm)
    · obtain ⟨u,hm,rfl⟩ := Finset.mem_image.mp hu
      exact (h.2.2 _).mpr (Or.inr hm)
  refine ⟨(Finset.subset_union_right.trans incl).trans (represented h),?_,?_⟩
  · exact (mixed apart h).symm.mono_right incl
  · let G := graph V (envelope V U)
    apply G.connected_iff_exists_forall_reachable.mpr
    refine ⟨⟨0,root⟩,?_⟩
    rintro ⟨y,hy⟩
    have recur {x : Nat} (rx : Reaches A.toList 0 x) :
        G.Reachable ⟨0,root⟩ ⟨x,(h.2.1 _).mp rx⟩ := by
      induction rx with
      | refl => exact .refl _
      | @step a b ra fb ne ab ih =>
        have adj : G.Adj ⟨a,(h.2.1 _).mp ra⟩ ⟨b,(h.2.1 _).mp (.step ra fb ne ab)⟩ :=
          ⟨fun e => ne (congrArg Subtype.val e),subset_envelope apart h (Finset.mem_toList.mp ab)⟩
        exact ih.trans adj.reachable
    exact recur ((h.2.1 _).mpr hy)

private theorem even_formal (V U : Finset Nat) (x : Nat) :
    2*x∈envelope V U ↔ x∈V ∨ x∈U := by
  simp [envelope,doubles,odds,Finset.mem_sdiff]

theorem sufficient {V U : Finset Nat} (root : 0∈V) (h : Conditions V U) :
    Fits V U (envelope V U) := by
  let A := envelope V U
  have zero : 0∈A.toList := Finset.mem_toList.mpr ((even_formal V U 0).mpr (Or.inl root))
  have noMix : Disjoint (sums V U) A := by
    apply Finset.disjoint_left.mpr
    intro s hs ha
    rcases Finset.mem_union.mp ha with even | odd
    · exact Finset.disjoint_left.mp h.2.1 hs even
    · exact (Finset.mem_sdiff.mp odd).2 hs
  have reach (x) : Reaches A.toList 0 x ↔ x∈V := by
    constructor
    · intro hx
      induction hx with
      | refl => exact root
      | @step a b _ hb _ ab ih =>
        rcases (even_formal V U b).mp (Finset.mem_toList.mp hb) with yes | no
        · exact yes
        · exact False.elim (Finset.disjoint_left.mp noMix (mem_sums.mpr ⟨a,ih,b,no,rfl⟩) (Finset.mem_toList.mp ab))
    · intro hx
      let G := graph V A
      have path := (G.reachable_iff_reflTransGen ⟨0,root⟩ ⟨x,hx⟩).mp (h.2.2.preconnected _ _)
      have follow {v : V} (p : Relation.ReflTransGen G.Adj ⟨0,root⟩ v) : Reaches A.toList 0 v.val := by
        induction p with
        | refl => exact .refl zero
        | @tail a b _ adj ih =>
          exact .step ih (Finset.mem_toList.mpr ((even_formal V U b.val).mpr (Or.inl b.property)))
            (fun e => adj.1 (Subtype.ext e)) (Finset.mem_toList.mpr adj.2)
      exact follow path
  refine ⟨(root_component_criterion _).mpr ⟨zero,?_⟩,reach,even_formal V U⟩
  intro s hs
  have represented : s∈sums V V := by
    rcases Finset.mem_union.mp (Finset.mem_toList.mp hs) with even | odd
    · rcases Finset.mem_union.mp even with dv | du
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp dv
        exact mem_sums.mpr ⟨v,hv,v,hv,by omega⟩
      · exact h.1 du
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp odd).1).1
  obtain ⟨x,hx,y,hy,eq⟩ := mem_sums.mp represented
  exact ⟨x,y,(reach x).mpr hx,(reach y).mpr hy,eq⟩

/-- The published feasibility conditions characterize existence; the same
explicit envelope contains every feasible normalized spectrum. -/
theorem largest_iff {V U : Finset Nat} (root : 0∈V) (apart : Disjoint V U) :
    Conditions V U ↔ Fits V U (envelope V U) ∧ ∀ A,Fits V U A → A⊆envelope V U := by
  exact ⟨fun c => ⟨sufficient root c,fun _ => subset_envelope apart⟩,fun h => necessary root apart h.1⟩

def weight (V : Finset Nat) (s : Nat) :=
  sInf {d : Nat | ∃ x∈V,∃ y∈V,x+y=s ∧ distance x y=d}

theorem bill_fixed {V U A : Finset Nat} (h : Fits V U A) :
    independentWitnessCost A.toList = ∑ s∈A,weight V s := by
  rw [independentWitnessCost,Walk.bill,Finset.sum_map_toList,Finset.toList_toFinset]
  apply Finset.sum_congr rfl
  intro s _
  unfold witnessCost witnessLengths weight
  congr 1
  ext d
  simp only [Set.mem_setOf_eq,h.2.1]
  constructor
  · rintro ⟨x,y,hx,hy,eq,e⟩; exact ⟨x,hx,y,hy,eq,e⟩
  · rintro ⟨x,hx,y,hy,eq,e⟩; exact ⟨x,y,hx,hy,eq,e⟩

theorem maximum_bill {V U : Finset Nat} (root : 0∈V) (apart : Disjoint V U) (c : Conditions V U) :
    (∀ A,Fits V U A → independentWitnessCost A.toList ≤ independentWitnessCost (envelope V U).toList) ∧
    independentWitnessCost (envelope V U).toList =
      (∑ s∈odds V,weight V s)+(∑ u∈U,weight V (2*u))-(∑ s∈odds V ∩ sums V U,weight V s) := by
  have fit := sufficient root c
  rw [bill_fixed fit]
  constructor
  · intro A h
    rw [bill_fixed h]
    exact Finset.sum_le_sum_of_subset (subset_envelope apart h)
  · have dv : Disjoint (doubles V) (doubles U) := by
      apply Finset.disjoint_left.mpr
      intro s a b
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp b
      change 2*u=2*v at eq
      exact Finset.disjoint_left.mp apart hv ((show u=v by omega) ▸ hu)
    have eo : Disjoint (doubles V∪doubles U) (odds V \ sums V U) := by
      apply Finset.disjoint_left.mpr
      intro s he ho
      have p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ho).1).2
      rcases Finset.mem_union.mp he with h | h <;> obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h <;> omega
    have zero (v) (hv : v∈V) : weight V (2*v)=0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.sInf_le
      exact ⟨v,hv,v,hv,by omega,by simp [distance]⟩
    have sumImage (X : Finset Nat) : (∑ s∈doubles X,weight V s)= ∑ v∈X,weight V (2*v) :=
      Finset.sum_image (fun a _ b _ eq => by change 2*a=2*b at eq; omega)
    have partition := Finset.sum_sdiff (f := weight V) (Finset.inter_subset_left : odds V ∩ sums V U ⊆ odds V)
    have same : odds V \ (odds V ∩ sums V U) = odds V \ sums V U := by ext s; simp
    rw [same] at partition
    rw [envelope,Finset.sum_union eo,Finset.sum_union dv,sumImage,sumImage,Finset.sum_eq_zero zero]
    omega

end
end HiddenDegree.FiniteEnvelope
