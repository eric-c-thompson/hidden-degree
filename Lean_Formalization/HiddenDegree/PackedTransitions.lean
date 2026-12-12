import HiddenDegree.BitFamilies
import HiddenDegree.UpwardEnumeration

namespace HiddenDegree.Enumeration.Packed
open BitFamilies

/-- A single bit position is the binary mask of an entire walk support. -/
def Has (d family B : Nat) := B < 2^d ∧ family.testBit B = true

def merge (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: is => f i ||| merge f is

theorem merge_bit (f : Nat → Nat) (is : List Nat) (B : Nat) :
    (merge f is).testBit B=true ↔ ∃ i∈is,(f i).testBit B=true := by
  induction is with
  | nil => simp [merge]
  | cons j js ih => simp [merge,ih]

def step (d ε i j X : Nat) :=
  insertLabel d (ε+2*j) (insertLabel d (ε+i+j) X)

theorem step_bit (d ε i j X B : Nat) :
    (step d ε i j X).testBit B=true ↔ B<2^d ∧ ∃ A, Has d X A ∧ B=pushMask ε i j A := by
  rw [step,insert_bit]
  constructor
  · rintro ⟨small,mid,hm,fin⟩
    obtain ⟨medium,A,hA,eq⟩ := (insert_bit ..).mp hm
    have lo : A≤mid := eq ▸ Nat.left_le_or
    exact ⟨small,A,⟨lt_of_le_of_lt lo medium,hA⟩,by unfold pushMask; rw [eq,fin]⟩
  · rintro ⟨small,A,⟨_,yes⟩,rfl⟩
    have medium : A ||| 2^(ε+i+j) ≤ pushMask ε i j A := Nat.left_le_or
    exact ⟨small,_,(insert_bit ..).mpr ⟨lt_of_le_of_lt medium small,A,yes,rfl⟩,rfl⟩

def incoming (d ε M : Nat) (look : Nat → Nat → Nat) (b j : Nat) :=
  (if j=0 then 2^(2^ε) else 0) ||| merge (fun i =>
    if Enabled ε M i j ∧ j-i≤b then step d ε i j (look (b-(j-i)) i) else 0)
    (List.range (M/2+1))

theorem incoming_iff {d ε M : Nat} (room : ε+2*(M/2)<d) (look : Nat → Nat → Nat)
    (b j B : Nat) (hj : j≤M/2) :
    Has d (incoming d ε M look b j) B ↔ (j=0 ∧ B=2^ε) ∨
      ∃ i≤M/2, ∃ A, Enabled ε M i j ∧ j-i≤b ∧ Has d (look (b-(j-i)) i) A ∧ B=pushMask ε i j A := by
  have small {k : Nat} (hk : k < d) : 2^k < 2^d := Nat.pow_lt_pow_right (by decide) hk
  have seed : (if j=0 then 2^(2^ε) else 0 : Nat).testBit B=true ↔ j=0 ∧ B=2^ε := by
    by_cases h : j=0 <;> simp [h,Nat.testBit_two_pow,eq_comm]
  simp only [Has,incoming,Nat.testBit_or,Bool.or_eq_true,seed,merge_bit,List.mem_range]
  constructor
  · rintro ⟨lt,h | ⟨i,hi,z⟩⟩
    · exact Or.inl h
    · split at z
      next allow =>
        obtain ⟨_,A,ha,eq⟩ := (step_bit ..).mp z
        exact Or.inr ⟨i,by omega,A,allow.1,allow.2,ha,eq⟩
      next => simp at z
  · rintro (⟨rfl,rfl⟩ | ⟨i,hi,A,e,c,⟨lt,yes⟩,rfl⟩)
    · exact ⟨small (by omega),Or.inl ⟨rfl,rfl⟩⟩
    · have size : pushMask ε i j A<2^d :=
        Nat.or_lt_two_pow (Nat.or_lt_two_pow lt (small (by omega))) (small (by omega))
      refine ⟨size,Or.inr ⟨i,by omega,?_⟩⟩
      rw [if_pos ⟨e,c⟩]
      exact (step_bit ..).mpr ⟨size,A,⟨lt,yes⟩,rfl⟩

def checkRows (d ε M limit : Nat) (look : Nat → Nat → Nat) : Bool :=
  (List.range (limit+1)).all fun b => (List.range (M/2+1)).all fun j =>
    look b j == incoming d ε M look b j

theorem checkRows_sound {d ε M limit : Nat} (room : ε+2*(M/2)<d)
    (look : Nat → Nat → Nat) (ok : checkRows d ε M limit look=true)
    (b j B : Nat) (hb : b≤limit) (hj : j≤M/2) :
    Has d (look b j) B ↔ Within ε M b j B := by
  apply table_correct (fun a i s => Has d (look a i) s) _ b j B hb hj
  intro a ha i hi s
  have q := List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_range.mpr (by omega))) i (List.mem_range.mpr (by omega))
  change (look a i == incoming d ε M look a i)=true at q
  conv_lhs => change Has d (look a i) s; rw [beq_iff_eq.mp q]
  exact incoming_iff room look a i s hi

end HiddenDegree.Enumeration.Packed
