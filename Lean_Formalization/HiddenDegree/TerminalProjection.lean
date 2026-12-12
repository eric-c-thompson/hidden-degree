import HiddenDegree.TerminalBudgets
import Mathlib.Data.Nat.Bitwise

namespace HiddenDegree.Enumeration.Projected
open Walk

/-- The first stored label is 1 for even walks and 2 for odd walks.
All labels from 3 onward retain their order. -/
def first (ε : Nat) := if ε=0 then 1 else 2

def label (ε k : Nat) := if k=0 then first ε else k+2

def project (ε B : Nat) :=
  (if B.testBit (first ε) then 1 else 0) ||| ((B >>> 3) <<< 1)

theorem project_bit (ε B k : Nat) : (project ε B).testBit k=B.testBit (label ε k) := by
  cases k with
  | zero => cases h : B.testBit (first ε) <;> simp [project,label,h]
  | succ k =>
    have off : (1:Nat).testBit (k+1)=false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    cases h : B.testBit (first ε) <;>
      simp [project,label,h,off,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.add_comm,Nat.add_assoc]

def index (ε a : Nat) : Option Nat :=
  if a=first ε then some 0 else if 3≤a then some (a-2) else none

theorem index_iff (ε a k : Nat) : index ε a=some k ↔ a=label ε k := by
  have small : first ε≤2 := by unfold first; split <;> decide
  unfold index label
  split_ifs <;> simp_all <;> omega

def mark (ε a P : Nat) :=
  match index ε a with
  | none => P
  | some k => P ||| 2^k

theorem project_mark (ε a B : Nat) :
    project ε (B ||| 2^a)=mark ε a (project ε B) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [project_bit,Nat.testBit_or,Nat.testBit_two_pow]
  cases what : index ε a with
  | none =>
    have diff : a≠label ε k := by intro e; have z := (index_iff ..).mpr e; rw [what] at z; contradiction
    simp [mark,what,project_bit,diff]
  | some i =>
    have same : a=label ε k ↔ i=k := by rw [←index_iff,what]; simp
    simp [mark,what,Nat.testBit_or,Nat.testBit_two_pow,project_bit,same]

def push (ε i j P : Nat) := mark ε (ε+2*j) (mark ε (ε+i+j) P)

theorem project_push (ε i j B : Nat) : project ε (pushMask ε i j B)=push ε i j (project ε B) := by
  simp only [pushMask,push,project_mark]

private theorem endLabel (ε h : Nat) (ks : List Nat) : ε+2*endpoint h ks∈emissions ε h ks := by
  induction ks generalizing h with
  | nil => simp [endpoint,emissions]
  | cons k ks ih => simp [endpoint,emissions,ih k]

private theorem bottom_bits {ε M b B : Nat} (parity : ε≤1)
    (w : Within ε M b (1-ε) B) :
    (B.testBit 0=decide (ε=0)) ∧ (B.testBit (if ε=0 then 2 else 1)=true) := by
  obtain ⟨ks,_,dest,rfl,_⟩ := w
  have root := (initial_run_mask ε ks ε).mpr (by simpa using vertex_emission ε 0 ks)
  have terminal := endLabel ε 0 ks
  rw [dest] at terminal
  rcases Nat.eq_zero_or_pos ε with rfl | hp
  · exact ⟨root,(initial_run_mask 0 ks 2).mpr terminal⟩
  · obtain rfl : ε=1 := by omega
    refine ⟨?_,root⟩
    have z : 0∉emissions 1 0 ks := by simp [emissions_shift 1 0 ks]
    cases eq : (follow 1 (initial 1) ks).mask.testBit 0
    · rfl
    · exact False.elim (z ((initial_run_mask 1 ks 0).mp eq))

/-- At a terminal state the two omitted bit positions are fixed by parity,
so comparing the compressed masks compares the complete emitted supports. -/
theorem terminal_injective {ε M b c A B : Nat} (parity : ε≤1)
    (x : Within ε M b (1-ε) A) (y : Within ε M c (1-ε) B) (eq : project ε A=project ε B) : A=B := by
  have bits (k : Nat) : A.testBit (label ε k)=B.testBit (label ε k) := by
    rw [←project_bit,←project_bit,eq]
  obtain ⟨a0,atop⟩ := bottom_bits parity x
  obtain ⟨b0,btop⟩ := bottom_bits parity y
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases large : 3≤k
  · have ix : label ε (k-2)=k := by simp [label,show k-2≠0 by omega]; omega
    simpa [ix] using bits (k-2)
  · have low := bits 0
    rcases Nat.eq_zero_or_pos ε with rfl | hp
    · simp [label,first] at low atop btop
      interval_cases k <;> first | exact a0.trans b0.symm | exact low | exact atop.trans btop.symm
    · obtain rfl : ε=1 := by omega
      simp [label,first] at low atop btop
      interval_cases k <;> first | exact a0.trans b0.symm | exact low | exact atop.trans btop.symm

end HiddenDegree.Enumeration.Projected
