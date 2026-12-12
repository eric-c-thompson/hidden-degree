import HiddenDegree.FiniteCutUpper
namespace HiddenDegree.FiniteCutUpper
open Walk FiniteEnvelope CutEnvelopePruning

theorem eval_mono {V L N : Finset Nat} {r t p} (sub : L⊆N) (ok : eval V N r t p=true) :
    eval V L r t p=true := by
  unfold eval at *
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at *
  exact ⟨(Finset.sum_le_sum_of_subset sub).trans ok.1,fun j hj =>
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (ok.2 j hj)⟩

def fast (r t p : Nat) (V : Finset Nat) :=
  eval V (permitted V ∅ (possible r V ∅)) r t p || fixed r t p V

theorem fast_sound {r t p V} (ok : fast r t p V=true) : fixed r t p V=true := by
  rcases Bool.or_eq_true_iff.mp ok with upper|done
  · unfold fixed
    apply decide_eq_true
    intro U member _
    apply eval_mono _ upper
    intro s hs
    simp only [envelope,Finset.mem_union,Finset.mem_sdiff] at hs
    simp only [permitted,Finset.empty_union,Finset.mem_union,Finset.mem_sdiff]
    rcases hs with (a|b)|⟨c,_⟩
    · exact Or.inl (Or.inl a)
    · exact Or.inl (Or.inr (Finset.image_subset_image (Finset.mem_powerset.mp member) b))
    · exact Or.inr ⟨c,fun h => by obtain ⟨_,_,_,he,_⟩ := mem_sums.mp h; simpa using he⟩
  · exact done

def inner (r : Nat) := (Finset.range r).erase 0
def bottom (r n : Nat) := (inner r).filter (·≤n)
def top (r n : Nat) := (inner r).filter (n<·)

def block (r t p n : Nat) (hi : Finset Nat) :=
  decide (∀ lo∈(bottom r n).powerset,fast r t p (vertices r (hi∪lo))=true)

theorem blocks {r t p n} (bounds : ∀ hi∈(top r n).powerset,block r t p n hi=true) :
    check r t p=true := by
  unfold check
  apply decide_eq_true
  intro T included
  let H := T.filter (n<·)
  let L := T.filter (·≤n)
  have sub : T⊆inner r := Finset.mem_powerset.mp included
  have hi : H⊆top r n := Finset.filter_subset_filter _ sub
  have lo : L⊆bottom r n := Finset.filter_subset_filter _ sub
  have cover : H∪L=T := by
    ext a
    by_cases h : a≤n
    · simp [H,L,h,Nat.not_lt.mpr h]
    · simp [H,L,h,Nat.lt_of_not_ge h]
  have h := bounds H (Finset.mem_powerset.mpr hi)
  unfold block at h
  have f := of_decide_eq_true h L (Finset.mem_powerset.mpr lo)
  rw [cover] at f
  exact fast_sound f

end HiddenDegree.FiniteCutUpper
