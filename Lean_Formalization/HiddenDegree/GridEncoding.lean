import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Carry-free coordinates and the squared norm in the grid construction of Section 6. -/
namespace HiddenDegree.GridEncoding

abbrev Point (d m : Nat) := Fin d → Fin m

def pack (B : Nat) : (d : Nat) → (Fin d → Nat) → Nat → Nat
  | 0,_,h => h
  | d+1,x,h => x 0+B*pack B d (fun i => x i.succ) h

theorem pack_formula (B d : Nat) (x : Fin d → Nat) (h : Nat) :
    pack B d x h = (∑ j,x j*B^j.val)+B^d*h := by
  induction d with
  | zero => simp [pack]
  | succ d ih =>
    rw [pack,ih,Fin.sum_univ_succ,Nat.mul_add,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    have e : (∑ j : Fin d,B*(x j.succ*B^j.val))=∑ j : Fin d,x j.succ*(B^j.val*B) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [e]
    ring

theorem pack_add (B d : Nat) (x y : Fin d → Nat) (h k : Nat) :
    pack B d x h+pack B d y k=pack B d (fun j => x j+y j) (h+k) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [pack]
    rw [← ih,Nat.mul_add]
    omega

theorem unpack {B : Nat} (d : Nat) {x y : Fin d → Nat} {h k : Nat}
    (pos : 0<B) (bx : ∀ j,x j<B) (by' : ∀ j,y j<B) (eq : pack B d x h=pack B d y k) :
    x=y ∧ h=k := by
  induction d with
  | zero => exact ⟨Subsingleton.elim _ _,eq⟩
  | succ d ih =>
    change x 0+B*pack B d _ h=y 0+B*pack B d _ k at eq
    have digit := congrArg (·%B) eq
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bx 0),Nat.mod_eq_of_lt (by' 0)] at digit
    have tail : pack B d (fun j => x j.succ) h=pack B d (fun j => y j.succ) k := by
      apply Nat.eq_of_mul_eq_mul_left pos
      omega
    obtain ⟨e,last⟩ := ih (fun j => bx j.succ) (fun j => by' j.succ) tail
    exact ⟨funext (Fin.cases digit (fun j => congrFun e j)),last⟩

private theorem pack_lt (B d : Nat) (x : Fin d → Nat) (h : Nat) (pos : 0<B) (bd : ∀ j,x j<B) :
    pack B d x h < (h+1)*B^d := by
  induction d with
  | zero => simp [pack]
  | succ d ih =>
    have lower := ih (fun j => x j.succ) (fun j => bd j.succ)
    have mul := Nat.mul_le_mul_left B (Nat.succ_le_of_lt lower)
    rw [pack,pow_succ]
    nlinarith [bd 0]

def normSq {d m : Nat} (x : Point d m) := ∑ j,(x j).val^2
def encode {d m : Nat} (x : Point d m) := pack (2*m) d (fun j => (x j).val) (normSq x)
def height (d m : Nat) := (d*m^2+1)*(2*m)^d

theorem encode_formula {d m : Nat} (x : Point d m) :
    encode x = (∑ j,(x j).val*(2*m)^j.val)+(2*m)^d*normSq x := pack_formula .. 

theorem encode_lt {d m : Nat} (hm : 2≤m) (x : Point d m) : encode x<height d m := by
  have norm : normSq x ≤ d*m^2 := by
    calc normSq x ≤ ∑ _j : Fin d,m^2 := Finset.sum_le_sum (fun j _ => Nat.pow_le_pow_left (x j).isLt.le 2)
         _ = _ := by simp
  exact (pack_lt (2*m) d _ _ (by omega) (fun j => by have := (x j).isLt; omega)).trans_le
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ norm))

theorem pair_data {d m : Nat} (hm : 2≤m) {a b x y : Point d m} (same : encode a+encode b=encode x+encode y) :
    (∀ j,(a j).val+(b j).val=(x j).val+(y j).val) ∧ normSq a+normSq b=normSq x+normSq y := by
  unfold encode at same
  rw [pack_add,pack_add] at same
  obtain ⟨e,k⟩ := unpack d (by omega : 0<2*m)
    (fun j => by have := (a j).isLt; have := (b j).isLt; omega)
    (fun j => by have := (x j).isLt; have := (y j).isLt; omega) same
  exact ⟨fun j => congrFun e j,k⟩

def distSq {d m : Nat} (a b : Point d m) : ℤ := ∑ j,((a j).val-(b j).val : ℤ)^2

theorem distance_identity {d m : Nat} (a b : Point d m) :
    distSq a b=2*((normSq a : ℤ)+(normSq b : ℤ))-(∑ j,((a j).val+(b j).val : ℤ)^2) := by
  unfold distSq normSq
  push_cast
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem distance_of_sum {d m : Nat} (hm : 2≤m) {a b x y : Point d m} (same : encode a+encode b=encode x+encode y) :
    distSq a b=distSq x y := by
  obtain ⟨digits,norm⟩ := pair_data hm same
  have n : (normSq a : ℤ)+normSq b=(normSq x : ℤ)+normSq y := by exact_mod_cast norm
  have digit (j) : ((a j).val:ℤ)+(b j).val=((x j).val:ℤ)+(y j).val := by exact_mod_cast digits j
  simp_rw [distance_identity,n,digit]

def Neighbors {d m : Nat} (a b : Point d m) : Prop :=
  ∃ j, ((a j).val+1=(b j).val ∨ (b j).val+1=(a j).val) ∧ ∀ k,k≠j → a k=b k

private theorem coord_bound {d m : Nat} (a b : Point d m) (j : Fin d) :
    ((a j).val-(b j).val : ℤ)^2 ≤ distSq a b :=
  Finset.single_le_sum (fun k _ => sq_nonneg (((a k).val:ℤ)-(b k).val)) (Finset.mem_univ j)

theorem neighbor_distance {d m : Nat} {a b : Point d m} (adj : Neighbors a b) : distSq a b=1 := by
  obtain ⟨j,unit,off⟩ := adj
  unfold distSq
  rw [Finset.sum_eq_single j]
  · rcases unit with h | h <;> have e : ((a j).val:ℤ)-(b j).val = -1 ∨ ((a j).val:ℤ)-(b j).val=1 := by omega
    all_goals rcases e with e | e <;> rw [e] <;> norm_num
  · intro k _ ne; simp [off _ ne]
  · simp

theorem doubled_unique {d m : Nat} (hm : 2≤m) {a x y : Point d m} (same : encode x+encode y=2*encode a) :
    x=a ∧ y=a := by
  rw [two_mul] at same
  have data := (pair_data hm same).1
  have dist := distance_of_sum hm same
  have zero : distSq a a=0 := by simp [distSq]
  have each (j) : (x j).val=(a j).val ∧ (y j).val=(a j).val := by
    have one := data j
    have le := coord_bound x y j
    rw [dist,zero] at le
    have e : ((x j).val:ℤ)-(y j).val=0 := by nlinarith [sq_nonneg (((x j).val:ℤ)-(y j).val)]
    omega
  exact ⟨funext (fun j => Fin.ext (each j).1),funext (fun j => Fin.ext (each j).2)⟩

theorem adjacent_unique {d m : Nat} (hm : 2≤m) {a b x y : Point d m} (adj : Neighbors a b)
    (same : encode x+encode y=encode a+encode b) : (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have data := (pair_data hm same).1
  have dist := (distance_of_sum hm same).trans (neighbor_distance adj)
  have delta (k) : ((x k).val:ℤ)-(y k).val ≤ 1 ∧ ((y k).val:ℤ)-(x k).val ≤ 1 := by
    have le := coord_bound x y k
    rw [dist] at le
    constructor <;> by_contra! bad <;> nlinarith
  obtain ⟨j,unit,off⟩ := adj
  have rest (k) (ne : k≠j) : x k=a k ∧ y k=a k := by
    have s := data k
    rw [← off k ne] at s
    have diff := delta k
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  have first := data j
  have diff := delta j
  have cases : ((x j).val=(a j).val ∧ (y j).val=(b j).val) ∨
      ((x j).val=(b j).val ∧ (y j).val=(a j).val) := by omega
  rcases cases with h | h
  · left
    constructor <;> funext k <;> by_cases e : k=j
    · exact e ▸ Fin.ext h.1
    · exact (rest k e).1
    · exact e ▸ Fin.ext h.2
    · exact (rest k e).2.trans (off k e)
  · right
    constructor <;> funext k <;> by_cases e : k=j
    · exact e ▸ Fin.ext h.1
    · exact (rest k e).1.trans (off k e)
    · exact e ▸ Fin.ext h.2
    · exact (rest k e).2

end HiddenDegree.GridEncoding
