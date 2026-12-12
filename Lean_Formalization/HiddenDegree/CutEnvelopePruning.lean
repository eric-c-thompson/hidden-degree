import HiddenDegree.FiniteEnvelope
import HiddenDegree.CutMultiplicity

/-! Upper certificates for all choices of inaccessible heights in a branch
of the finite optimization. The graph connectivity hypothesis is retained in Fits. -/
namespace HiddenDegree.CutEnvelopePruning
open Walk FiniteEnvelope

theorem fixed_price {V U A : Finset Nat} (h : Fits V U A) (s : Nat) :
    witnessCost A.toList s = weight V s := by
  unfold witnessCost witnessLengths weight
  congr 1
  ext d
  simp only [Set.mem_setOf_eq,h.2.1]
  constructor
  · rintro ⟨x,y,hx,hy,sum,cost⟩
    exact ⟨x,hx,y,hy,sum,cost⟩
  · rintro ⟨x,hx,y,hy,sum,cost⟩
    exact ⟨x,y,hx,hy,sum,cost⟩

noncomputable def cut (V L : Finset Nat) (j : Nat) :=
  (L.filter fun s => (s-weight V s)/2≤j ∧ j<(s+weight V s)/2).card

theorem fixed_cut {V U A : Finset Nat} (h : Fits V U A) (j : Nat) :
    crossingMultiplicity A.toList j=cut V A j := by
  unfold crossingMultiplicity cut witnessLeft witnessRight
  simp only [Finset.toList_toFinset,fixed_price h]

def permitted (V selected undecided : Finset Nat) :=
  doubles V ∪ doubles (selected∪undecided) ∪ (odds V \ sums V selected)

theorem permits {V U A sel todo : Finset Nat} (apart : Disjoint V U) (fit : Fits V U A)
    (required : sel⊆U) (complete : U⊆sel∪todo) : A⊆permitted V sel todo := by
  intro s hs
  have h := subset_envelope apart fit hs
  simp only [envelope,Finset.mem_union,Finset.mem_sdiff] at h
  simp only [permitted,Finset.mem_union,Finset.mem_sdiff]
  rcases h with (a|b)|⟨odd,unmixed⟩
  · exact Or.inl (Or.inl a)
  · exact Or.inl (Or.inr (Finset.image_subset_image complete b))
  · refine Or.inr ⟨odd,fun bad => unmixed ?_⟩
    obtain ⟨x,hx,y,hy,e⟩ := mem_sums.mp bad
    exact mem_sums.mpr ⟨x,hx,y,required hy,e⟩

theorem bounds {V U A sel todo : Finset Nat} (apart : Disjoint V U) (fit : Fits V U A)
    (required : sel⊆U) (complete : U⊆sel∪todo) :
    independentWitnessCost A.toList ≤ ∑ s∈permitted V sel todo,weight V s ∧
    ∀ j, crossingMultiplicity A.toList j≤cut V (permitted V sel todo) j := by
  have included := permits apart fit required complete
  refine ⟨(bill_fixed fit).le.trans (Finset.sum_le_sum_of_subset included),fun j => ?_⟩
  rw [fixed_cut fit]
  exact Finset.card_le_card (Finset.filter_subset_filter _ included)

/-- Necessary tests on each undecided inaccessible vertex. -/
def possible (r : Nat) (V selected : Finset Nat) :=
  (Finset.range (r+1)).filter fun u => u∉V ∧ 2*u∈sums V V ∧
    Disjoint (sums V {u}) (doubles V ∪ doubles selected) ∧ 2*u∉sums V selected

theorem still_possible {r} {V U A sel : Finset Nat} (root : 0∈V) (apart : Disjoint V U)
    (fit : Fits V U A) (hc : ∀ u∈U,u≤r) (required : sel⊆U) :
    U ⊆ possible r V sel := by
  have c := necessary root apart fit
  intro u hu
  have two : 2*u∈doubles U := Finset.mem_image.mpr ⟨u,hu,rfl⟩
  have mixed {s} {W : Finset Nat} (sub : W⊆U) (hs : s∈sums V W) : s∈sums V U := by
    obtain ⟨x,hx,y,hy,sum⟩ := mem_sums.mp hs
    exact mem_sums.mpr ⟨x,hx,y,sub hy,sum⟩
  have separate := Finset.disjoint_left.mp c.2.1
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hc u hu)),
    fun here => Finset.disjoint_left.mp apart here hu,c.1 two,Finset.disjoint_left.mpr ?_,?_⟩
  · intro s hs used
    apply separate (mixed (Finset.singleton_subset_iff.mpr hu) hs)
    exact (Finset.union_subset_union_right (Finset.image_subset_image required)) used
  · intro hs
    exact separate (mixed required hs) (Finset.mem_union_right _ two)

end HiddenDegree.CutEnvelopePruning
