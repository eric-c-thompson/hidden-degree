import HiddenDegree.ProgressionFreeStars

/-! The private-spoke and ternary-digit families at the start of Appendix A. -/
namespace HiddenDegree.TernaryStars
open Walk ProgressionFreeStars MidpointGraphs PolynomialBounds PolynomialFibers PolynomialConsequences
noncomputable section

theorem leaf_midpoint {H : Finset Nat} (odd : ∀ x∈H,x%2=1) {x y : Nat} (hx : x∈H) (hy : y∈H)
    (ne : x≠y) :
    (reachableGraph (labels H)).Adj ⟨x,mem_vertices.mpr ((star_vertices odd _).mpr (Or.inr hx))⟩
      ⟨y,mem_vertices.mpr ((star_vertices odd _).mpr (Or.inr hy))⟩ ↔ (x+y)/2∈H := by
  have ox := odd _ hx
  have oy := odd _ hy
  constructor
  · rintro ⟨_,edge⟩
    rcases mem_labels.mp edge with z | leaf | ⟨m,hm,e⟩
    · change x+y=0 at z; omega
    · have bad := odd _ leaf
      change (x+y)%2=1 at bad; omega
    · change 2*m=x+y at e
      rwa [show (x+y)/2=m by omega]
  · intro mid
    exact ⟨fun e => ne (congrArg Subtype.val e),mem_labels.mpr (Or.inr (Or.inr ⟨_,mid,by change 2*((x+y)/2)=x+y; omega⟩))⟩

def digits : Nat → Finset Nat
  | 0 => {0}
  | m+1 => (digits m).image (3*·) ∪ (digits m).image (fun x => 3*x+1)

def heights (m : Nat) := (digits m).image (fun x => 1+2*x)

def encode {m : Nat} (w : Fin m → Fin 2) : Nat := ∑ j,(w j).val * 3^j.val

private theorem encode_cons {m} (w : Fin (m+1) → Fin 2) :
    encode w = 3*encode (fun j => w j.succ)+ (w 0).val := by
  rw [encode,Fin.sum_univ_succ,encode,Finset.mul_sum]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mem_digits (m x : Nat) : x∈digits m ↔ ∃ w : Fin m → Fin 2,encode w=x := by
  induction m generalizing x with
  | zero => simp [digits,encode,eq_comm]
  | succ m ih =>
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h <;>
        obtain ⟨w,rfl⟩ := (ih _).mp ht
      · exact ⟨Fin.cons 0 w,by simp [encode_cons,Fin.cons_zero,Fin.cons_succ]⟩
      · exact ⟨Fin.cons 1 w,by simp [encode_cons,Fin.cons_zero,Fin.cons_succ]⟩
    · rintro ⟨w,rfl⟩
      have small := (ih _).mpr ⟨fun j => w j.succ,rfl⟩
      have bound := (w 0).isLt
      rw [encode_cons]
      rcases (show (w 0).val=0 ∨ (w 0).val=1 by omega) with e | e
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,small,by simp [e]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,small,by simp [e]⟩)

theorem mem_heights (m x : Nat) : x∈heights m ↔ ∃ w : Fin m → Fin 2,1+2*encode w=x := by
  simp only [heights,Finset.mem_image,mem_digits]
  constructor
  · rintro ⟨d,⟨w,rfl⟩,e⟩; exact ⟨w,e⟩
  · rintro ⟨w,e⟩; exact ⟨_,⟨w,rfl⟩,e⟩

private theorem blocks (m : Nat) : Disjoint ((digits m).image (3*·)) ((digits m).image (fun x => 3*x+1)) := by
  apply Finset.disjoint_left.mpr
  rintro x h₁ h₂
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨b,_,e⟩ := Finset.mem_image.mp h₂
  omega

theorem cardinal (m : Nat) : (digits m).card=2^m := by
  induction m with
  | zero => simp [digits]
  | succ m ih =>
    rw [digits,Finset.card_union_of_disjoint (blocks m),
      Finset.card_image_of_injective _ (by intro a b e; change 3*a=3*b at e; omega),
      Finset.card_image_of_injective _ (by intro a b e; change 3*a+1=3*b+1 at e; omega),ih,pow_succ]
    omega

theorem digit_half {m : Nat} (i : Fin m) :
    2*(Finset.univ.filter (fun w : Fin m → Fin 2 => w i=1)).card=2^m := by
  classical
  let flip (w : Fin m → Fin 2) := Function.update w i (1-w i)
  have flipAt (w : Fin m → Fin 2) : flip w i=1-w i := by simp [flip]
  have invol : Function.Involutive flip := by
    intro w
    funext j
    by_cases e : j=i
    · subst j
      rw [flipAt,flipAt]
      exact sub_sub_cancel _ _
    · simp [flip,Function.update_of_ne e]
  let ones := Finset.univ.filter (fun w : Fin m → Fin 2 => w i=1)
  let zeros := Finset.univ.filter (fun w : Fin m → Fin 2 => ¬w i=1)
  have eq : ones.image flip=zeros := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      have e := (Finset.mem_filter.mp hv).2
      simp [zeros,flipAt,e]
    · intro hw
      have ne := (Finset.mem_filter.mp hw).2
      have v : w i=0 := Fin.ext (by have := (w i).isLt; have : (w i).val≠1 := fun e => ne (Fin.ext e); omega)
      exact Finset.mem_image.mpr ⟨flip w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [flipAt,v]⟩,invol w⟩
  have equal := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ invol.injective] at equal
  have union : ones∪zeros=Finset.univ := by ext w; simp [ones,zeros,Classical.em]
  have disj : Disjoint ones zeros := Finset.disjoint_left.mpr (fun w ho hz =>
    (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp ho).2)
  have all := Finset.card_union_of_disjoint disj
  rw [union] at all
  have count : (Finset.univ : Finset (Fin m → Fin 2)).card=2^m := by simp
  change 2*ones.card=2^m
  omega

theorem free_digits (m : Nat) : ThreeAPFree (digits m : Set Nat) := by
  induction m with
  | zero =>
    apply threeAPFree_iff_eq_right.mpr
    simp [digits]
  | succ m ih =>
    apply threeAPFree_iff_eq_right.mpr
    intro a ha b hb c hc e
    have prev := threeAPFree_iff_eq_right.mp ih
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb <;>
      rcases Finset.mem_union.mp hc with hc | hc <;>
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha <;> obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb <;>
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc <;>
      first | omega | have := prev hi hj hk (by omega); omega

theorem free_heights (m : Nat) : ThreeAPFree (heights m : Set Nat) := by
  apply threeAPFree_iff_eq_right.mpr
  intro a ha b hb c hc e
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
  have := threeAPFree_iff_eq_right.mp (free_digits m) hi hj hk (by omega)
  omega

private theorem sum_digits (m : Nat) : 4*(∑ x∈digits m,x) + 2^m = 2^m*3^m := by
  induction m with
  | zero => simp [digits]
  | succ m ih =>
    rw [digits,Finset.sum_union (blocks m),
      Finset.sum_image (by intro x _ y _ e; change 3*x=3*y at e; omega),
      Finset.sum_image (by intro x _ y _ e; change 3*x+1=3*y+1 at e; omega),
      Finset.sum_add_distrib,← Finset.mul_sum]
    simp only [Finset.sum_const,smul_eq_mul,mul_one,cardinal,pow_succ]
    nlinarith

private theorem extrema (m : Nat) : ∃ t∈digits m,1+2*t=3^m ∧ ∀ d∈digits m,d≤t := by
  induction m with
  | zero => exact ⟨0,by simp [digits],rfl,by simp [digits]⟩
  | succ m ih =>
    obtain ⟨t,ht,top,bound⟩ := ih
    refine ⟨3*t+1,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩),by rw [pow_succ,← top]; ring,?_⟩
    intro d hd
    rcases Finset.mem_union.mp hd with h | h <;> obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h <;>
      have := bound v hv <;> omega

theorem exact_family (m : Nat) :
    let H := heights m
    let S := actualOddLabels (labels H)
    S.sup id=1+2*3^m ∧ minimumDegree S (odd_spectrum_realizable (realizable H))=1+2^m*(3^m+1) := by
  have odd (v) (hv : v∈heights m) : v%2=1 := by obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hv; omega
  obtain ⟨t,ht,top,bound⟩ := extrema m
  have largest : 3^m∈heights m := Finset.mem_image.mpr ⟨t,ht,top⟩
  have limit (v) (hv : v∈heights m) : v≤3^m := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    have := bound _ hz; omega
  dsimp only
  constructor
  · apply le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := id) (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨2*3^m,mem_labels.mpr (Or.inr (Or.inr ⟨_,largest,rfl⟩)),rfl⟩)))
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    rcases mem_labels.mp ha with rfl | h | ⟨v,hv,rfl⟩
    · dsimp; omega
    · have := limit _ h; dsimp; omega
    · have := limit _ hv; dsimp; omega
  · rw [star_minimum odd (free_heights m),heights,Finset.sum_image (by intro x _ y _ e; change 1+2*x=1+2*y at e; omega),
      Finset.sum_add_distrib,← Finset.mul_sum]
    simp only [Finset.sum_const,smul_eq_mul,mul_one,cardinal]
    nlinarith [sum_digits m]

end
end HiddenDegree.TernaryStars
