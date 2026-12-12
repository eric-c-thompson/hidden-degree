import HiddenDegree.CutEnvelopePruning
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace HiddenDegree.FiniteCutUpper
open Walk FiniteEnvelope CutEnvelopePruning

def distances (V : Finset Nat) (s : Nat) :=
  ((V.product V).filter (fun p => p.1+p.2=s)).image (fun p => distance p.1 p.2)

def price (V : Finset Nat) (s : Nat) :=
  let ds := distances V s
  if h : ds.Nonempty then ds.min' h else 0

theorem price_eq (V : Finset Nat) (s : Nat) : price V s=weight V s := by
  have eq : {d : Nat | ∃ x∈V,∃ y∈V,x+y=s ∧ distance x y=d}=(↑(distances V s) : Set Nat) := by
    ext d
    simp only [Set.mem_setOf_eq,Finset.mem_coe,distances,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨x,hx,y,hy,eq,cost⟩
      exact ⟨(x,y),⟨Finset.mem_product.mpr ⟨hx,hy⟩,eq⟩,cost⟩
    · rintro ⟨⟨x,y⟩,⟨pair,eq⟩,cost⟩
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp pair
      exact ⟨x,hx,y,hy,eq,cost⟩
  unfold weight
  rw [eq]
  simp only [price]
  split
  · exact (Finset.Nonempty.csInf_eq_min' ‹_›).symm
  · have e := Finset.not_nonempty_iff_eq_empty.mp ‹_›
    simp [e]

def eval (V L : Finset Nat) (r total peak : Nat) : Bool :=
  decide ((∑ s∈L,price V s)≤total) &&
    (List.range r).all (fun j => decide ((L.filter fun s =>
      (s-price V s)/2≤j ∧ j<(s+price V s)/2).card≤peak))

theorem eval_sound {V L r t p} (ok : eval V L r t p=true) :
    (∑ s∈L,weight V s)≤t ∧ ∀ j<r,cut V L j≤p := by
  unfold eval at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨by simpa only [price_eq] using ok.1,?_⟩
  intro j hj
  simpa only [cut,price_eq] using of_decide_eq_true (List.all_eq_true.mp ok.2 j (List.mem_range.mpr hj))

/-- All admissible choices of inaccessible vertices lie in this powerset.
The two cheap disjointness tests are necessary even if some reachable
vertices would be disconnected for this choice. -/
def fixed (r t p : Nat) (V : Finset Nat) : Bool :=
  decide (∀ U∈(possible r V ∅).powerset,
    doubles U⊆sums V V ∧ Disjoint (sums V U) (doubles V∪doubles U) →
      eval V (envelope V U) r t p=true)

theorem fixed_sound {r t p} {V U A : Finset Nat} (ok : fixed r t p V=true)
    (root : 0∈V) (apart : Disjoint V U) (fit : Fits V U A) (cap : ∀ u∈U,u≤r) :
    independentWitnessCost A.toList ≤ t ∧ ∀ j<r,crossingMultiplicity A.toList j≤p := by
  have insert := still_possible root apart fit cap (Finset.empty_subset U)
  have all := of_decide_eq_true (p := ∀ W∈(possible r V ∅).powerset,
    doubles W⊆sums V V ∧ Disjoint (sums V W) (doubles V∪doubles W) →
      eval V (envelope V W) r t p=true) ok
  have need := necessary root apart fit
  have h := eval_sound (all U (Finset.mem_powerset.mpr insert) ⟨need.1,need.2.1⟩)
  have inc := subset_envelope apart fit
  rw [bill_fixed fit]
  exact ⟨(Finset.sum_le_sum_of_subset inc).trans h.1,fun j hj => by
    rw [fixed_cut fit]
    exact (Finset.card_le_card (Finset.filter_subset_filter _ inc)).trans (h.2 j hj)⟩

def vertices (r : Nat) (T : Finset Nat) := insert 0 (insert r T)

def check (r t p : Nat) : Bool :=
  decide (∀ T∈((Finset.range r).erase 0).powerset, fixed r t p (vertices r T)=true)

theorem check_sound {r t p} {V U A : Finset Nat} (ok : check r t p=true)
    (root : 0∈V) (top : r∈V) (capV : ∀ v∈V,v≤r)
    (apart : Disjoint V U) (fit : Fits V U A) (capU : ∀ u∈U,u≤r) :
    independentWitnessCost A.toList ≤ t ∧ ∀ j<r,crossingMultiplicity A.toList j≤p := by
  let T := (V.erase r).erase 0
  have sub : T⊆(Finset.range r).erase 0 := by
    intro x hx
    obtain ⟨nonzero,inner⟩ := Finset.mem_erase.mp hx
    obtain ⟨ne,member⟩ := Finset.mem_erase.mp inner
    exact Finset.mem_erase.mpr ⟨nonzero,Finset.mem_range.mpr (lt_of_le_of_ne (capV x member) ne)⟩
  have eq : vertices r T=V := by
    ext x
    simp only [vertices,T,Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro (rfl|rfl|⟨_,_,h⟩) <;> assumption
    · intro hx; by_cases x=0 <;> by_cases x=r <;> simp_all
  have all := of_decide_eq_true (p := ∀ W∈((Finset.range r).erase 0).powerset,
    fixed r t p (vertices r W)=true) ok
  have state := all T (Finset.mem_powerset.mpr sub)
  rw [eq] at state
  exact fixed_sound state root apart fit capU
/-- Apply the finite certificate directly to a realizable label set with
maximum reachable height r. The inaccessible set is recovered from that
label set, so it need not be supplied by a certificate producer. -/
theorem universal {r t p} {A : Finset Nat} (ok : check r t p=true)
    (real : OddWalkRealizable A.toList) (hit : Reaches A.toList 0 r)
    (maximal : ∀ x,Reaches A.toList 0 x → x≤r) :
    independentWitnessCost A.toList≤t ∧ ∀ j<r,crossingMultiplicity A.toList j≤p := by
  let V := MidpointGraphs.vertices A.toList
  let U := InaccessibleCharging.holes A.toList
  have reachable (x) : x∈V ↔ Reaches A.toList 0 x := MidpointGraphs.mem_vertices
  have hole (x) : x∈U ↔ 2*x∈A.toList ∧ ¬Reaches A.toList 0 x := by
    simp [U,InaccessibleCharging.holes,mem_formalVertices,MidpointGraphs.mem_vertices]
  have form (x) : 2*x∈A ↔ x∈V ∨ x∈U := by
    rw [reachable,hole]
    by_cases hx : Reaches A.toList 0 x
    · simp [hx,Finset.mem_toList.mp hx.formal]
    · simp [hx]
  have fit : Fits V U A := ⟨real,fun x => (reachable x).symm,form⟩
  have rz : Reaches A.toList 0 0 := .refl (by simpa using ((root_component_criterion _).mp real).1)
  have disj : Disjoint V U := Finset.disjoint_left.mpr (fun x hx hu => ((hole x).mp hu).2 ((reachable x).mp hx))
  apply check_sound ok ((reachable 0).mpr rz) ((reachable r).mpr hit) (fun x hx => maximal x ((reachable x).mp hx)) disj fit
  intro u hu
  obtain ⟨x,y,hx,hy,e⟩ := ((root_component_criterion _).mp real).2 _ ((hole u).mp hu).1
  have := maximal x hx
  have := maximal y hy
  omega

end HiddenDegree.FiniteCutUpper
