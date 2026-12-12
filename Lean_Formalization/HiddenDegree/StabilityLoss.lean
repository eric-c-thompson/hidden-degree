import HiddenDegree.TentEquality
import HiddenDegree.ForcedCuts

namespace HiddenDegree.StabilityLoss
open Walk TentWeights TentEquality
open scoped Classical
noncomputable section

def missing (A : List Nat) (r : Nat) := (oddSums r).filter (·∉A)
def total (A : List Nat) (r : Nat) := ∑ s∈oddSums r,saving A r s
def interior (A : List Nat) (r : Nat) (η : ℝ) := (oddSums r).filter (fun s =>
  s∈A ∧ ∃ x y, Reaches A 0 x ∧ Reaches A 0 y ∧ x≤y ∧ x+y=s ∧
    η*r ≤ (x : ℝ) ∧ (y : ℝ) ≤ (1-η)*r)

theorem allowed_loss {A : List Nat} {r s : Nat} (h : OddWalkRealizable A)
    (cap : ∀ a∈A,a≤2*r) (hs : s∈A) :
    saving A r s = 2*min (witnessLeft A s) (r-witnessRight A s) := by
  obtain ⟨_,hy,lr,sum,cost⟩ := shortest_witness_endpoints h hs
  have b := cap _ hy.formal
  have e := loss lr (show witnessRight A s≤r by omega)
  simpa [saving,received,hs,sum,cost] using e

private theorem odd_card (r : Nat) : (oddSums r).card=r := by
  rw [oddSums,Finset.card_image_of_injective _ (by intro a b eq; change 2*a+1=2*b+1 at eq; omega),Finset.card_range]

theorem missing_bound (A : List Nat) (r : Nat) :
    (missing A r).card^2 ≤ 8*total A r + 4*(missing A r).card := by
  let P := missing A r
  let k := P.card
  let b := k/4
  let near := P.filter (fun s => tent r s<b)
  let far := P \ near
  have subset : near ⊆ Finset.range b ∪ (Finset.range b).image (fun t => 2*r-t) := by
    intro s hs
    obtain ⟨hm,small⟩ := Finset.mem_filter.mp hs
    have cap := (mem_oddSums.mp (Finset.mem_filter.mp hm).1).2
    unfold tent at small
    by_cases lo : s<b
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr lo)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨2*r-s,Finset.mem_range.mpr (by omega),by omega⟩)
  have card := Finset.card_le_card subset
  have union := Finset.card_union_le (Finset.range b) ((Finset.range b).image (fun t => 2*r-t))
  have imageBound := Finset.card_image_le (s := Finset.range b) (f := fun t => 2*r-t)
  simp only [Finset.card_range] at union imageBound
  have split := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun s => tent r s<b) P)
  change far.card+near.card=k at split
  have farSub : far ⊆ oddSums r := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have low (s) (hs : s∈far) : b≤saving A r s := by
    obtain ⟨p,no⟩ := Finset.mem_sdiff.mp hs
    have out := (Finset.mem_filter.mp p).2
    have ge : b≤tent r s := by
      by_contra! neq
      exact no (Finset.mem_filter.mpr ⟨p,neq⟩)
    simpa [saving,received,out] using ge
  have sum := (Finset.sum_le_sum low).trans (Finset.sum_le_sum_of_subset farSub)
  simp only [Finset.sum_const,smul_eq_mul] at sum
  change far.card*b ≤ total A r at sum
  have blocks : 2*far.card≥k := by dsimp [b] at *; omega
  have rem : k≤4*b+3 := by dsimp [b]; omega
  have first := Nat.mul_le_mul_left k rem
  have second := Nat.mul_le_mul_right b blocks
  change k^2≤8*total A r+4*k
  nlinarith

private theorem interior_iff {A : List Nat} {r s : Nat} {η : ℝ} (h : OddWalkRealizable A)
    (hs : s∈oddSums r) (inA : s∈A) : s∈interior A r η ↔
    η*r ≤ (witnessLeft A s : ℝ) ∧ (witnessRight A s : ℝ) ≤ (1-η)*r := by
  obtain ⟨hl,hr,ord,sum,_⟩ := shortest_witness_endpoints h inA
  constructor
  · intro mem
    obtain ⟨_,_,x,y,hx,hy,le,eq,lo,hi⟩ := Finset.mem_filter.mp mem
    obtain ⟨xl,ry⟩ := smallest_witness_interval h inA hx hy le eq
    exact ⟨lo.trans (by exact_mod_cast xl),(by exact_mod_cast ry : (witnessRight A s : ℝ)≤y) |>.trans hi⟩
  · rintro ⟨lo,hi⟩
    exact Finset.mem_filter.mpr ⟨hs,inA,_,_,hl,hr,ord,sum,lo,hi⟩

theorem interior_bounds {A : List Nat} {r : Nat} (h : OddWalkRealizable A) (cap : ∀ s∈A,s≤2*r)
    (η : ℝ) (pos : 0<η) :
    2*η*r*(interior A r η).card ≤ (total A r : ℝ) ∧
    (total A r : ℝ) ≤ (r : ℝ)*((missing A r).card+(interior A r η).card)+2*η*(r : ℝ)^2 := by
  let P := interior A r η
  let B := missing A r
  let O := oddSums r
  have idx : P⊆O := Finset.filter_subset _ _
  have point (s) (hs : s∈O) (a : s∈A) :
      s∈P ↔ 2*η*r ≤ (saving A r s : ℝ) := by
    obtain ⟨_,hy,_,_,_⟩ := shortest_witness_endpoints h a
    have b := cap _ hy.formal
    rw [interior_iff h hs a,allowed_loss h cap a]
    push_cast [Nat.cast_sub (show witnessRight A s≤r by omega),Nat.cast_min]
    rw [mul_assoc]
    constructor
    · rintro ⟨lo,hi⟩
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact le_min lo (by linarith)
    · intro le
      constructor <;> linarith [min_le_left (witnessLeft A s : ℝ) ((r:ℝ)-witnessRight A s),
        min_le_right (witnessLeft A s : ℝ) ((r:ℝ)-witnessRight A s)]
  have lo := Finset.sum_le_sum (s := P) (fun s hp => (point s (idx hp) (Finset.mem_filter.mp hp).2.1).mp hp)
  have inc := Finset.sum_le_sum_of_subset (f := saving A r) idx
  have upper (s) (hs : s∈O) : (saving A r s : ℝ) ≤
      (if s∈B then (r:ℝ) else 0)+(if s∈P then (r:ℝ) else 0)+2*η*r := by
    have simple : saving A r s≤r := by
      have op := mem_oddSums.mp hs
      unfold saving tent
      omega
    have sr : (saving A r s : ℝ)≤r := by exact_mod_cast simple
    have nn : 0≤2*η*r := by positivity
    by_cases a : s∈A
    · have nb : s∉B := fun hb => (Finset.mem_filter.mp hb).2 a
      by_cases p : s∈P
      · simp only [if_pos p,if_neg nb]; linarith
      · have := mt (point s hs a).mpr p
        simp only [if_neg p,if_neg nb]; linarith
    · have bm : s∈B := Finset.mem_filter.mpr ⟨hs,a⟩
      simp only [if_pos bm]
      split_ifs <;> linarith [show (0:ℝ)≤r by positivity]
  have budget := Finset.sum_le_sum upper
  have totalCast : (total A r : ℝ) = ∑ s∈O,(saving A r s : ℝ) := by unfold total; push_cast; rfl
  have weighted (X : Finset Nat) (sub : X⊆O) :
      (∑ s∈O,if s∈X then (r:ℝ) else 0)=(X.card:ℝ)*r := by
    rw [← Finset.sum_filter]
    have eq : O.filter (·∈X)=X := by ext s; simp only [Finset.mem_filter]; exact ⟨And.right,fun e => ⟨sub e,e⟩⟩
    simp [eq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,weighted B (Finset.filter_subset _ _),weighted P idx] at budget
  have oc : O.card=r := odd_card r
  simp only [Finset.sum_const,nsmul_eq_mul,oc] at lo budget
  have incR : (∑ s∈P,(saving A r s : ℝ)) ≤ (total A r : ℝ) := by exact_mod_cast inc
  refine ⟨by change 2*η*r*P.card ≤ _; nlinarith,?_⟩
  change (total A r : ℝ) ≤ r*((B.card:ℝ)+P.card)+2*η*(r:ℝ)^2
  rw [totalCast]
  nlinarith

end
end HiddenDegree.StabilityLoss
