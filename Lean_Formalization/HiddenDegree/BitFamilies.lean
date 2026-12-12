import Mathlib.Data.Nat.Bitwise

/-! One bit of a family encodes one entire support.  Inserting a label is the
image of the family under bitwise union with that label's singleton. -/
namespace HiddenDegree.BitFamilies

/-- A bit-set with address z selected precisely when z has label k. -/
def stripe : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, k =>
    let stride := 2^d
    if k=d then (2^stride-1) <<< stride
    else let l := stripe d k; l ||| (l <<< stride)

theorem stripe_bit (d k m : Nat) :
    (stripe d k).testBit m=true ↔ m<2^d ∧ m.testBit k=true := by
  induction d generalizing m with
  | zero =>
    by_cases z : m=0 <;> simp [stripe,z] <;> omega
  | succ d ih =>
    have pos := Nat.two_pow_pos d
    by_cases top : k=d
    · subst k
      rw [stripe,if_pos rfl]
      simp only [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
        Bool.and_eq_true,decide_eq_true_eq]
      rw [Nat.pow_succ]
      constructor
      · rintro ⟨ge,lt⟩
        have eq : m=2^d+(m-2^d) := by omega
        have bit := Nat.testBit_two_pow_add_eq (m-2^d) d
        rw [← eq,Nat.testBit_lt_two_pow lt] at bit
        exact ⟨by omega,bit⟩
      · rintro ⟨lt,bit⟩; have ge := Nat.ge_two_pow_of_testBit bit; omega
    · simp only [stripe,if_neg top,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq,ih,Nat.pow_succ]
      by_cases lo : m < 2^d
      · have b : m < 2^d*2 := by omega
        simp [lo,b,show ¬m≥2^d by omega]
      · by_cases hi : m<2^d*2
        · have ge : 2^d≤m := by omega
          have rem : m-2^d<2^d := by omega
          have eq : m=2^d+(m-2^d) := by omega
          have bits : (m-2^d).testBit k=m.testBit k := by
            rcases lt_or_gt_of_ne top with h | h
            · rw [eq,Nat.testBit_two_pow_add_gt h]; congr 1; omega
            · have bound : 2^d*2≤2^k := by
                rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) h
              rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi bound),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le rem (Nat.pow_le_pow_right (by decide) h.le))]
          simp [lo,hi,ge,rem,bits]
        · have outside : ¬m-2^d<2^d := by omega
          simp [lo,hi,outside]

theorem mark_label (x k : Nat) : x ||| 2^k = if x.testBit k then x else x+2^k := by
  induction x using Nat.binaryRec generalizing k with
  | zero => simp
  | bit b x ih =>
    cases k with
    | zero =>
      change Nat.bit b x ||| Nat.bit true 0 = if (Nat.bit b x).testBit 0 then _ else _
      rw [Nat.lor_bit,Nat.testBit_bit_zero]
      cases b <;> simp [Nat.bit_true,Nat.bit_false] <;> omega
    | succ k =>
      have pow : 2^(k+1)=Nat.bit false (2^k) := by simp [Nat.bit_false,Nat.pow_succ,Nat.mul_comm]
      rw [pow,Nat.lor_bit,Nat.testBit_bit_succ,ih]
      cases h : x.testBit k <;> cases b <;> simp [h,Nat.bit_true,Nat.bit_false] <;> omega

def insertLabel (d k family : Nat) := (family ||| (family <<< (2^k))) &&& stripe d k

theorem insert_bit (d k X m : Nat) : (insertLabel d k X).testBit m=true ↔
    m<2^d ∧ ∃ s, X.testBit s=true ∧ s ||| 2^k=m := by
  simp only [insertLabel,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,stripe_bit]
  constructor
  · rintro ⟨old,small,bit⟩
    refine ⟨small,?_⟩
    rcases old with old | ⟨ge,old⟩
    · exact ⟨m,old,by simp [mark_label,bit]⟩
    · have eq : 2^k+(m-2^k)=m := by omega
      have flip := Nat.testBit_two_pow_add_eq (m-2^k) k
      rw [eq,bit] at flip
      have low : (m-2^k).testBit k=false := by
        cases h : (m-2^k).testBit k
        · rfl
        · rw [h] at flip; contradiction
      exact ⟨m-2^k,old,by rw [mark_label,low]; simp; omega⟩
  · rintro ⟨small,s,old,rfl⟩
    have set : (s ||| 2^k).testBit k=true := by simp [Nat.testBit_two_pow]
    refine ⟨?_,small,set⟩
    rw [mark_label]
    cases h : s.testBit k <;> simp [h,old]

end HiddenDegree.BitFamilies
