import HiddenDegree.LadderEntry
import HiddenDegree.CompulsoryCrossings

namespace HiddenDegree.CompulsoryEntryTravel
open Walk EvenShadow LadderEntry WalkRealization PolynomialFibers
open private enter enter_adm enter_cost enter_support from HiddenDegree.EvenShadow

/-- Equality of the reachable heights and of the edges on them after translating
the positive even component. Labels at loops are regular doubled heights. -/
structure Unchanged (A : List Nat) (E : Finset Nat) : Prop where
  heights : ∀ x, Reaches (translated E) 0 x ↔ Reaches A 0 x
  edges : ∀ x y, Reaches A 0 x → Reaches A 0 y → x≠y →
    (x+y∈translated E ↔ x+y∈A)

theorem internal_labels {A : List Nat} {u : Nat} (h : OddWalkRealizable A)
    (same : Unchanged A (augmentedSpectrum A u)) (a : Nat) :
    a∈internal (augmentedSpectrum A u) ↔ a∈A := by
  let E := augmentedSpectrum A u
  constructor
  · intro mem
    obtain ⟨label,x,y,hx,hy,sum⟩ := mem_internal.mp mem
    have rx := (same.heights x).mp hx
    have ry := (same.heights y).mp hy
    by_cases eq : x=y
    · rw [← sum,← eq,← Nat.two_mul]
      exact rx.formal
    · rw [← sum] at label ⊢
      exact (same.edges x y rx ry eq).mp label
  · intro ha
    obtain ⟨x,y,hx,hy,sum,_⟩ := witnessCost_attained h ha
    apply mem_internal.mpr
    exact ⟨mem_translated.mpr ((mem_augmented ..).mpr (Or.inr (Or.inr ⟨a,ha,rfl⟩))),
      x,y,(same.heights x).mpr hx,(same.heights y).mpr hy,sum⟩

def openCosts (A : List Nat) (u : Nat) : Set Nat :=
  {d | ∃ xs, endpoint u xs=0 ∧ (∀ a,a∈emissions 0 u xs ↔ a∈A) ∧ Walk.length u xs=d}

theorem minimum_open {A : List Nat} {u : Nat} (hr : OddWalkRealizable A) (ru : Reaches A 0 u)
    (same : Unchanged A (augmentedSpectrum A u))
    (compulsory : ∀ w,Viable (augmentedSpectrum A u) w → w=u)
    (fresh : ∀ a∈A,2+a≠1+u) :
    minimumDegree _ (augment_accessible hr ru).2=2+u+sInf (openCosts A u) := by
  let E := augmentedSpectrum A u
  let he : Realizable E := (augment_accessible hr ru).2
  have hz : 0∈E := Finset.mem_insert_self ..
  obtain ⟨w,xs,viable,done,_,valid,support,budget⟩ := minimum_entry_trace he hz
  obtain rfl := compulsory w viable
  have full (a) : a∈emissions 0 w xs ↔ a∈A := by
    constructor
    · exact fun ha => (internal_labels hr same a).mp (valid a ha)
    · intro ha
      have inc : 2+a∈E := (mem_augmented ..).mpr (Or.inr (Or.inr ⟨a,ha,rfl⟩))
      rcases (support _).mp inc with no | start | ⟨b,hb,eq⟩
      · omega
      · exact ((fresh a ha) (by omega)).elim
      · have : b=a := by omega
        simpa [this] using hb
  have witness : Walk.length w xs ∈ openCosts A w := ⟨xs,done,full,rfl⟩
  have lo := Nat.sInf_le witness
  obtain ⟨best,ends,emits,price⟩ := Nat.sInf_mem (s := openCosts A w) ⟨_,witness⟩
  have rep : Represents E (enter w best) := by
    simp only [Represents,hz,if_true]
    exact ⟨(enter_adm ..).mpr ends,enter_support emits⟩
  obtain ⟨p,deg,spec⟩ := representing_polynomial rep
  have up := minimumDegree_le he p spec
  rw [enter_cost,price] at deg
  change minimumDegree E he=_
  omega

end HiddenDegree.CompulsoryEntryTravel
