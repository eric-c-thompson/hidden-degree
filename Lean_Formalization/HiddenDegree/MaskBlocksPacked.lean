import HiddenDegree.BitFamilies

namespace HiddenDegree.BitFamilies.Blocks

def lo (l a : Nat) := a % 2^l
def hi (l a : Nat) := a >>> l
def join (l H L : Nat) := 2^l*H+L

theorem join_parts (l a : Nat) : join l (hi l a) (lo l a)=a := by
  simpa only [join,hi,lo,Nat.shiftRight_eq_div_pow] using Nat.div_add_mod a (2^l)

theorem lo_join {l L : Nat} (H : Nat) (valid : L<2^l) : lo l (join l H L)=L := by
  simp [lo,join,Nat.add_mod,Nat.mod_eq_of_lt valid]

theorem hi_join {l L : Nat} (H : Nat) (valid : L<2^l) : hi l (join l H L)=H := by
  simp [hi,join,Nat.shiftRight_eq_div_pow,Nat.mul_comm (2^l) H,Nat.add_comm _ L,
    Nat.add_mul_div_right,Nat.div_eq_of_lt valid,Nat.two_pow_pos]

theorem parts_eq {l x y : Nat} (high : hi l x=hi l y) (low : lo l x=lo l y) : x=y := by
  rw [←join_parts l x,←join_parts l y,high,low]

private theorem parts_or (l x y : Nat) :
    lo l (x ||| y)=lo l x ||| lo l y ∧ hi l (x ||| y)=hi l x ||| hi l y :=
  ⟨Nat.or_mod_two_pow,Nat.shiftRight_or_distrib⟩

theorem low_mark {l k : Nat} (lk : k < l) (x : Nat) :
    hi l (x ||| 2^k)=hi l x ∧ lo l (x ||| 2^k)=lo l x ||| 2^k := by
  obtain ⟨low,high⟩ := parts_or l x (2^k)
  have small := Nat.pow_lt_pow_right (by decide : 1<2) lk
  simp [lo,hi,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small] at low high ⊢
  exact ⟨high,low⟩

theorem high_mark {l k : Nat} (lk : l ≤ k) (x : Nat) :
    hi l (x ||| 2^k)=hi l x ||| 2^(k-l) ∧ lo l (x ||| 2^k)=lo l x := by
  have split : (2:Nat)^k=join l (2^(k-l)) 0 := by
    simp only [join,Nat.add_zero,←Nat.pow_add]; congr 1; omega
  obtain ⟨low,high⟩ := parts_or l x (2^k)
  rw [split,hi_join _ (Nat.two_pow_pos l)] at high
  rw [split,lo_join _ (Nat.two_pow_pos l),Nat.or_zero] at low
  rw [split]
  exact ⟨high,low⟩

private theorem predecessors (k H : Nat) (T : Nat → Prop) :
    (∃ a,T a ∧ a ||| 2^k=H) ↔ H.testBit k=true ∧ (T H ∨ T (H-2^k)) := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨by simp,?_⟩
    rw [mark_label]
    cases eq : a.testBit k <;> simp [ha]
  · rintro ⟨bit,t|t⟩
    · exact ⟨H,t,by rw [mark_label,bit]; rfl⟩
    · have h := Nat.ge_two_pow_of_testBit bit
      have sum : 2^k+(H-2^k)=H := by omega
      have flip := Nat.testBit_two_pow_add_eq (H-2^k) k
      rw [sum,bit] at flip
      have off : (H-2^k).testBit k=false := by
        cases eq : (H-2^k).testBit k
        · rfl
        · rw [eq] at flip; contradiction
      exact ⟨_,t,by rw [mark_label,off]; simp; omega⟩

def Has (l : Nat) (X : Nat → Nat) (a : Nat) :=
  (X (hi l a)).testBit (lo l a)=true

/-- Store one bitmap for each high part. A high label combines two source
blocks. A low label acts entirely inside one block. -/
def markBlock (l k : Nat) (X : Nat → Nat) (H : Nat) :=
  if k < l then insertLabel l k (X H)
  else if H.testBit (k-l) then X H ||| X (H-2^(k-l)) else 0

theorem mark_iff (l k : Nat) (X : Nat → Nat) (a : Nat) :
    Has l (markBlock l k X) a ↔ ∃ s,Has l X s ∧ s ||| 2^k=a := by
  have small (z : Nat) : lo l z<2^l := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases lk : k < l
  · simp only [Has,markBlock,if_pos lk,insert_bit]
    constructor
    · rintro ⟨_,v,yes,eq⟩
      have lim : v<2^l := lt_of_le_of_lt (eq ▸ Nat.left_le_or) (small a)
      let s := join l (hi l a) v
      have high : hi l s=hi l a := hi_join _ lim
      have low : lo l s=v := lo_join _ lim
      exact ⟨s,by rwa [high,low],parts_eq ((low_mark lk s).1.trans high)
        (by rw [(low_mark lk s).2,low,eq])⟩
    · rintro ⟨s,yes,rfl⟩
      obtain ⟨high,low⟩ := low_mark lk s
      exact ⟨small _,lo l s,high ▸ yes,low.symm⟩
  · have hk : l≤k := by omega
    have expected : Has l (markBlock l k X) a ↔
        ∃ H,(X H).testBit (lo l a)=true ∧ H ||| 2^(k-l)=hi l a := by
      rw [predecessors]
      unfold Has markBlock
      rw [if_neg lk]; cases eq : (hi l a).testBit (k-l) <;> simp [eq,Nat.testBit_or]
    rw [expected]
    constructor
    · rintro ⟨H,yes,eq⟩
      let s := join l H (lo l a)
      have high : hi l s=H := hi_join _ (small a)
      have low : lo l s=lo l a := lo_join _ (small a)
      exact ⟨s,by simpa [Has,high,low] using yes,parts_eq (by rw [(high_mark hk s).1,high,eq])
        ((high_mark hk s).2.trans low)⟩
    · rintro ⟨s,yes,rfl⟩
      obtain ⟨high,low⟩ := high_mark hk s
      exact ⟨hi l s,by rwa [low],high.symm⟩

end HiddenDegree.BitFamilies.Blocks
