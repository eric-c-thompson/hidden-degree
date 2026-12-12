import HiddenDegree.MaskBlocksPacked
import HiddenDegree.PackedPopcount

/-! Sum the set bits of a bitmap with one round of exact integer arithmetic
per address bit. The split lemma excludes carries between independent halves. -/
namespace HiddenDegree.Enumeration.Projected.ParallelCount
open BitFamilies.Blocks

def laneMask : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, k => if k=d then 2^(2^d)-1 else
      let m := laneMask d k
      (m <<< (2^d)) + m

def step (d k X : Nat) :=
  let m := laneMask d k
  (X &&& m) + ((X >>> (2^k)) &&& m)

def sweep (d : Nat) : Nat → Nat → Nat
  | 0,X => lo (2^d) X
  | k+1,X => step d k (sweep d k X)

private theorem mask_repeat {d k : Nat} (h : k<d) :
    laneMask (d+1) k=join (2^d) (laneMask d k) (laneMask d k) := by
  simp only [laneMask,if_neg h.ne,Nat.shiftLeft_eq,join,Nat.mul_comm]

private theorem mask_size {d k : Nat} (h : k<d) :
    laneMask d k < 2^(2^d-2^k) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases eq : k=d
    · subst k
      rw [laneMask,if_pos rfl,Nat.pow_succ,Nat.mul_two,Nat.add_sub_cancel]
      have := Nat.two_pow_pos (2^d)
      omega
    · have lt : k<d := by omega
      have small := ih lt
      have bound : laneMask d k<2^(2^d) :=
        small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
      have ge := Nat.pow_le_pow_right (by decide : 0<2) lt.le
      have size : 2^(d+1)-2^k=2^d+(2^d-2^k) := by rw [Nat.pow_succ]; omega
      rw [mask_repeat lt,join,size,Nat.pow_add]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ small)
      rw [Nat.mul_succ]
      omega

private theorem no_carry {d k : Nat} (h : k<d) (X : Nat) : step d k X<2^(2^d) := by
  have m := mask_size h
  have pos := Nat.two_pow_pos k
  have ge := Nat.pow_le_pow_right (by decide : 0<2) h.le
  have le : 2^(2^d-2^k+1)≤2^(2^d) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at le
  have a : X &&& laneMask d k ≤ laneMask d k := Nat.and_le_right
  have b : (X >>> (2^k)) &&& laneMask d k ≤ laneMask d k := Nat.and_le_right
  simp only [step]
  omega

private theorem masked_halves {l t m : Nat} (room : t≤l) (small : m<2^(l-t)) (X : Nat) :
    ((X >>> t) &&& join l m m) =
      join l ((hi l X >>> t) &&& m) ((lo l X >>> t) &&& m) := by
  have ml : m<2^l := small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have al : (lo l X >>> t) &&& m < 2^l := lt_of_le_of_lt Nat.and_le_right ml
  apply parts_eq (l := l)
  · rw [hi_join _ al]
    change ((X >>> t) &&& join l m m) >>> l=_
    rw [Nat.shiftRight_and_distrib,←Nat.shiftRight_add,Nat.add_comm t l,Nat.shiftRight_add]
    rw [show join l m m >>> l = m from hi_join _ ml]
    rfl
  · rw [lo_join _ al]
    change ((X >>> t) &&& join l m m) % 2^l=_
    rw [Nat.and_mod_two_pow,show join l m m % 2^l=m from lo_join _ ml]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases valid : i<l-t
    · have x : t+i<l := by omega
      have y : i<l := by omega
      simp [lo,Nat.testBit_mod_two_pow,x,y]
    · have b := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp valid)))
      simp [b]

private theorem step_split {d k : Nat} (h : k<d) (X : Nat) :
    step (d+1) k X=join (2^d) (step d k (hi (2^d) X)) (step d k (lo (2^d) X)) := by
  have p := mask_size h
  have bare := masked_halves (t := 0) (l := 2^d) (m := laneMask d k) (Nat.zero_le _)
    (p.trans_le (Nat.pow_le_pow_right (by decide) (by rw [Nat.sub_zero]; exact Nat.sub_le ..))) X
  simp only [Nat.shiftRight_zero] at bare
  simp only [step,mask_repeat h,bare,masked_halves (Nat.pow_le_pow_right (by decide) h.le) p X]
  simp only [join,Nat.mul_add]
  omega

private theorem sweep_lt {d k : Nat} (h : k≤d) (X : Nat) : sweep d k X<2^(2^d) := by
  cases k with
  | zero => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | succ k => exact no_carry (by omega) _

private theorem sweep_split {d k : Nat} (h : k≤d) (X : Nat) :
    sweep (d+1) k X=join (2^d) (sweep d k (hi (2^d) X)) (sweep d k (lo (2^d) X)) := by
  induction k with
  | zero =>
    unfold sweep
    have b : 2^(2^(d+1))=2^(2^d)*2^(2^d) := by rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]
    apply parts_eq (l := 2^d)
    · rw [hi_join _ (show lo (2^d) (lo (2^d) X)<2^(2^d) from Nat.mod_lt _ (Nat.two_pow_pos _))]
      simp only [hi,lo,b,Nat.shiftRight_eq_div_pow,Nat.mod_mul_right_div_self]
    · rw [lo_join _ (show lo (2^d) (lo (2^d) X)<2^(2^d) from Nat.mod_lt _ (Nat.two_pow_pos _))]
      simp [lo,b]
  | succ k ih =>
    have lt : k<d := h
    rw [sweep,step_split lt,ih lt.le,hi_join _ (sweep_lt lt.le _),lo_join _ (sweep_lt lt.le _)]
    rfl

theorem sweep_eq_pop (d X : Nat) : sweep d d X=pop d X := by
  induction d generalizing X with
  | zero =>
    by_cases h : X%2=1 <;> simp [sweep,lo,pop,Nat.testBit_zero,h] <;> omega
  | succ d ih =>
    have small := sweep_lt (le_refl d) (lo (2^d) X)
    have high := sweep_lt (le_refl d) (hi (2^d) X)
    rw [sweep,sweep_split (le_refl d)]
    simp only [step,laneMask,if_true,Nat.and_two_pow_sub_one_eq_mod]
    have L := lo_join (sweep d d (hi (2^d) X)) small
    have H := hi_join (sweep d d (hi (2^d) X)) small
    unfold lo at L
    unfold hi at H
    simp only [lo,hi] at high ⊢
    simp only [lo,hi] at L H
    rw [L,H,Nat.mod_eq_of_lt high,ih,ih]
    by_cases z : X=0
    · subst X
      simp [pop_correct,addresses]
    · conv_rhs => rw [pop,if_neg z]

theorem checked_count {ε M d b : Nat} (he : ε≤1) (init : ε≤M) (pos : 0<d)
    (room : ε+2*(M/2)≤d+1) (dest : 1-ε≤M/2) (look : Nat → Nat → Nat) (word : Nat → Nat)
    (ok : upperCheck d ε M b look word=true) :
    (paritySpectra ε M).card=sweep d d (look b (1-ε)) :=
  (count_from_certificate he init pos room dest look word ok).trans (sweep_eq_pop ..).symm

end HiddenDegree.Enumeration.Projected.ParallelCount
