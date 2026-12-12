import HiddenDegree.CutParallelGates
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace HiddenDegree.CutParallelTally
open CutParallelWords CutParallelGates ShortestCutPairs Enumeration

/-- Structural recursion exposes the finite carry chain to kernel reduction. -/
def carry : Nat → List Nat → List Nat
  | m,[] => if m=0 then [] else [m]
  | m,w::ws => if m=0 then w::ws else (w ^^^ m)::carry (w &&& m) ws

theorem carry_eq (m : Nat) (ws : List Nat) : carry m ws=increment m ws := by
  induction ws generalizing m with
  | nil => rw [carry,increment]
  | cons w ws ih => rw [carry,increment]; simp only [ih]

/-- Add the counters in every lane simultaneously. -/
def add : List Nat → List Nat → List Nat
  | [],ys => ys
  | x::xs,[] => x::xs
  | x::xs,y::ys => (x ^^^ y)::carry (x &&& y) (add xs ys)

theorem read_add (i : Nat) (xs ys : List Nat) : CutParallelWords.read i (add xs ys)=CutParallelWords.read i xs+CutParallelWords.read i ys := by
  induction xs generalizing ys with
  | nil => simp [add,CutParallelWords.read]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add,CutParallelWords.read]
    | cons y ys =>
      simp only [add,CutParallelWords.read,carry_eq,read_increment,ih]
      have h : digit (x ^^^ y) i+2*digit (x &&& y) i=digit x i+digit y i := by
        simp only [digit,Nat.testBit_xor,Nat.testBit_and]
        cases x.testBit i <;> cases y.testBit i <;> decide
      omega

def sum (f : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => add (f n) (sum f n)

theorem read_sum (i : Nat) (f : Nat → List Nat) (n : Nat) :
    CutParallelWords.read i (sum f n)=∑ x∈Finset.range n,CutParallelWords.read i (f x) := by
  induction n with
  | zero => simp [sum,CutParallelWords.read]
  | succ n ih => simp [sum,read_add,ih,Finset.sum_range_succ,Nat.add_comm]

/-- Count gated edges that cross a specified cut. -/
def atCut (r : Nat) (edge : Nat → Nat → Nat) (j : Nat) : List Nat :=
  sum (fun x => if x≤j then
    sum (fun y => if j<y then [edge x y] else []) (r+1)
    else []) (r+1)

theorem read_atCut (r i : Nat) (edge : Nat → Nat → Nat) (W : Finset Nat)
    (rep : ∀ x y,(edge x y).testBit i=true ↔ PossibleEdge W x y) (j : Nat) :
    CutParallelWords.read i (atCut r edge j)=count r W j := by
  have measured (x y : Nat) : digit (edge x y) i=if PossibleEdge W x y then 1 else 0 := by
    by_cases h : PossibleEdge W x y
    · simp [digit,(rep x y).mpr h,h]
    · have b : (edge x y).testBit i=false := Bool.eq_false_iff.mpr (fun yes => h ((rep x y).mp yes))
      simp [digit,b,h]
  unfold count pairs
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_filter]
  erw [Finset.sum_product]
  rw [atCut,read_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases lo : x≤j
  · simp only [if_pos lo,read_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hi : j<y <;> by_cases e : PossibleEdge W x y <;>
      simp [hi,lo,e,CutParallelWords.read,measured]
  · simp [lo,CutParallelWords.read]

/-- One bit per reachable-vertex set requiring a refined inaccessible-set
check. An unset bit establishes both inequalities for *every* legal choice
of inaccessible heights associated with that reachable set. -/
def flagged (r d h t p : Nat) :=
  let edge := gate (full d) r (wire r d h)
  let crosses := atCut r edge
  above (full d) (sum crosses r) t |||
    Packed.merge (fun j => above (full d) (crosses j) p) (List.range r)

theorem passes {r d h t p i : Nat} (hi : i<2^d) (ok : (flagged r d h t p).testBit i=false) :
    (∑ j∈Finset.range r,count r (V r ((h <<< d) ||| i)) j)≤t ∧
    ∀ j<r,count r (V r ((h <<< d) ||| i)) j≤p := by
  let W := V r ((h <<< d) ||| i)
  have cap : ∀ x∈W,x≤r := by
    intro x hx
    simp only [W,V,Finset.mem_insert,Finset.mem_filter,Finset.mem_range] at hx
    omega
  let edge := gate (full d) r (wire r d h)
  have rep (x y) : (edge x y).testBit i=true ↔ PossibleEdge W x y :=
    gate_iff (full_bit hi) (wire_bit hi) cap x y
  have value := read_atCut r i edge W rep
  have no : ¬(flagged r d h t p).testBit i=true := by simp [ok]
  simp only [flagged,Nat.testBit_or,Bool.or_eq_true,Packed.merge_bit,List.mem_range,
    read_above i _ (full_bit hi),read_sum] at no
  change ¬(t < (∑ j∈Finset.range r,CutParallelWords.read i (atCut r edge j)) ∨
    ∃ j,j<r ∧ p<CutParallelWords.read i (atCut r edge j)) at no
  simp only [value] at no
  exact ⟨Nat.le_of_not_gt (fun gt => no (Or.inl gt)),fun j hj =>
    Nat.le_of_not_gt (fun gt => no (Or.inr ⟨j,hj,gt⟩))⟩
end HiddenDegree.CutParallelTally
