import HiddenDegree.CutParallelWords
import HiddenDegree.ShortestCutPairs
import HiddenDegree.PackedTransitions
namespace HiddenDegree.CutParallelGates
open ShortestCutPairs CutParallelWords Enumeration

def reject (full : Nat) (rows : List Nat) (f : Nat → Nat) := full ^^^ Packed.merge f rows

private theorem reject_bit {i full} (on : full.testBit i=true) (rows : List Nat) (f : Nat → Nat) :
    (reject full rows f).testBit i=true ↔ ∀ j∈rows,(f j).testBit i=false := by
  simp only [reject,Nat.testBit_xor,on,Bool.true_xor,Bool.not_eq_true']
  rw [←Bool.not_eq_true, Packed.merge_bit]
  push_neg
  simp

def nearer (v : Nat → Nat) (x y t : Nat) :=
  if x<t ∧ 2*t≤x+y then v t &&& v (x+y-t) else 0

def mixed (v : Nat → Nat) (u a : Nat) :=
  if (u+a)%2=0 then v a &&& v ((u+a)/2) else 0

def gate (full r : Nat) (v : Nat → Nat) (x y : Nat) :=
  if x<y then
    v x &&& v y &&& reject full (List.range (r+1)) (nearer v x y) &&&
      (if (x+y)%2=1 then full else reject full (List.range (r+1)) (mixed v ((x+y)/2)))
  else 0

/-- Bitwise exclusion of each closer representation and each forbidden
mixed sum has exactly the intended arithmetic meaning in every lane. -/
theorem gate_iff {i full r : Nat} {v : Nat → Nat} {V : Finset Nat}
    (on : full.testBit i=true) (decode : ∀ x,(v x).testBit i=true ↔ x∈V)
    (cap : ∀ x∈V,x≤r) (x y) : (gate full r v x y).testBit i=true ↔ PossibleEdge V x y := by
  by_cases lt : x<y
  · simp only [gate,if_pos lt,Nat.testBit_and,Bool.and_eq_true,decode,reject_bit on]
    have inner : (∀ t∈List.range (r+1),(nearer v x y t).testBit i=false) ↔
        ∀ t∈V,x<t → 2*t≤x+y → x+y-t∉V := by
      constructor
      · intro all t ht lo hi bad
        have zero := all t (List.mem_range.mpr (Nat.lt_succ_of_le (cap t ht)))
        simp [nearer,lo,hi,Nat.testBit_and,(decode _).mpr ht,(decode _).mpr bad] at zero
      · intro all t _
        unfold nearer
        split
        · rename_i h
          by_cases ht : t∈V
          · have n := all t ht h.1 h.2
            have b : (v (x+y-t)).testBit i=false := Bool.eq_false_iff.mpr (fun yes => n ((decode _).mp yes))
            simp [Nat.testBit_and,b]
          · have b := Bool.eq_false_iff.mpr (fun yes => ht ((decode _).mp yes))
            simp [Nat.testBit_and,b]
        · simp
    have outer (u) : (∀ a∈List.range (r+1),(mixed v u a).testBit i=false) ↔
        ∀ a∈V,∀ b∈V,u+a≠2*b := by
      constructor
      · intro all a ha b hb eq
        have zero := all a (List.mem_range.mpr (Nat.lt_succ_of_le (cap a ha)))
        have ev : (u+a)%2=0 := by omega
        have half : (u+a)/2=b := by omega
        simp [mixed,ev,half,Nat.testBit_and,(decode _).mpr ha,(decode _).mpr hb] at zero
      · intro all a _
        unfold mixed
        split
        · rename_i even
          by_cases h : a∈V
          · have notmem : (u+a)/2∉V := fun b => all a h _ b (by omega)
            have n := Bool.eq_false_iff.mpr (fun yes => notmem ((decode _).mp yes))
            simp [Nat.testBit_and,n]
          · have n := Bool.eq_false_iff.mpr (fun yes => h ((decode _).mp yes))
            simp [Nat.testBit_and,n]
        · simp
    rw [inner]
    by_cases odd : (x+y)%2=1
    · simp [odd,on,PossibleEdge,lt,and_assoc]
    · simp only [odd,if_false,reject_bit on,outer,PossibleEdge,lt,true_and,false_or,and_assoc]
  · simp [gate,lt,PossibleEdge]

/-- The low d interior heights vary within a chunk. Higher interior
heights are fixed by the ordinary mask h. The two ends are present. -/
def full (d : Nat) := 2^(2^d)-1
def wire (r d h x : Nat) :=
  if x=0 ∨ x=r then full d else if x<r then
    if x-1<d then BitFamilies.stripe d (x-1) else if h.testBit (x-1-d) then full d else 0
  else 0

def V (r m : Nat) := insert 0 (insert r ((Finset.range r).filter (fun x => x≠0 ∧ m.testBit (x-1)=true)))

theorem full_bit {d i} (hi : i<2^d) : (full d).testBit i=true := by
  simpa [full,Nat.testBit_two_pow_sub_one] using hi

theorem wire_bit {r d h i} (hi : i<2^d) (x : Nat) :
    (wire r d h x).testBit i=true ↔ x∈V r ((h <<< d) ||| i) := by
  simp only [V,Finset.mem_insert,Finset.mem_filter,Finset.mem_range,Nat.testBit_or,Nat.testBit_shiftLeft]
  unfold wire
  split_ifs with ends small below bit
  · simp only [full_bit hi,true_iff]; tauto
  · rw [BitFamilies.stripe_bit]
    simp_all
  · have above := Nat.testBit_lt_two_pow (i := x-1) (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))
    simp_all [Nat.le_of_not_gt,full_bit hi]
  · have above := Nat.testBit_lt_two_pow (i := x-1) (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))
    simp_all [Nat.le_of_not_gt]
  · simp_all
end HiddenDegree.CutParallelGates
