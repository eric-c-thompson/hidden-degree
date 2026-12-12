import HiddenDegree.BitFamilies
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-! Each bit position is a different reachable-vertex set. A binary
counter uses one natural number for each of its binary places. -/
namespace HiddenDegree.CutParallelWords

def digit (w i : Nat) := (w.testBit i).toNat
def read (i : Nat) : List Nat → Nat
  | [] => 0
  | w::ws => digit w i+2*read i ws

def increment (m : Nat) (ws : List Nat) : List Nat :=
  if m=0 then ws else match ws with
    | [] => [m]
    | x::xs => (x ^^^ m)::increment (x &&& m) xs
termination_by ws.length
decreasing_by simp_wf

private theorem half_adder (m w i) :
    digit (w ^^^ m) i + 2*digit (w &&& m) i = digit w i + digit m i := by
  simp only [digit,Nat.testBit_xor,Nat.testBit_and]
  cases w.testBit i <;> cases m.testBit i <;> decide

theorem read_increment (i m : Nat) (ws : List Nat) :
    read i (increment m ws)=read i ws+digit m i := by
  induction ws generalizing m with
  | nil => by_cases z : m=0 <;> simp [increment,z,read,digit]
  | cons w ws ih =>
    by_cases z : m=0
    · simp [increment,z,digit]
    · rw [increment,if_neg z]
      simp only [read,ih]
      have := half_adder m w i
      omega

/-- Increment by 2^k in precisely the selected lanes. -/
def shifted (m : Nat) : Nat → List Nat → List Nat
  | 0,ws => increment m ws
  | k+1,[] => 0::shifted m k []
  | k+1,w::ws => w::shifted m k ws

theorem read_shifted (i m k : Nat) (ws) :
    read i (shifted m k ws)=read i ws+2^k*digit m i := by
  induction k generalizing ws with
  | zero => simp [shifted,read_increment]
  | succ k ih =>
    cases ws <;> simp only [shifted,read,digit,Nat.zero_testBit,Bool.toNat_false,Nat.zero_add,
      ih,pow_succ] <;> ring

/-- Highest-bit-first comparison against the same ordinary threshold in
every lane. The low bit can break a tie in the upper bits. -/
def above (full : Nat) : List Nat → Nat → Nat
  | [],_ => 0
  | w::ws,t => above full ws (t/2) ||| (if t%2=0 then w &&& equal full ws (t/2) else 0)
where equal (full : Nat) : List Nat → Nat → Nat
  | [],t => if t=0 then full else 0
  | w::ws,t => equal full ws (t/2) &&& (if t%2=1 then w else full ^^^ w)

theorem read_equal (i full : Nat) (on : full.testBit i=true) (ws : List Nat) (t : Nat) :
    (above.equal full ws t).testBit i=true ↔ read i ws=t := by
  induction ws generalizing t with
  | nil => by_cases e : t=0 <;> simp [above.equal,read,e,on,eq_comm]
  | cons w ws ih =>
    simp only [above.equal,Nat.testBit_and,Bool.and_eq_true,ih,read,digit]
    by_cases e : t%2=1 <;> cases b : w.testBit i <;>
      simp [e,b,Nat.testBit_xor,on] <;> omega

theorem read_above (i full : Nat) (on : full.testBit i=true) (ws : List Nat) (t) :
    (above full ws t).testBit i=true ↔ t<read i ws := by
  induction ws generalizing t with
  | nil => simp [above,read]
  | cons w ws ih =>
    simp only [above,Nat.testBit_or,Bool.or_eq_true,ih,read,digit]
    by_cases e : t%2=0 <;> cases b : w.testBit i <;>
      simp [e,b,Nat.testBit_and,read_equal i full on] <;> omega

end HiddenDegree.CutParallelWords
