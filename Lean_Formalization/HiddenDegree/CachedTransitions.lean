import HiddenDegree.RowBlocks
import Lean

/-! Verify stripe constants once and factor the common destination label out of the
union of all predecessor families. Both changes preserve the original recurrence. -/
namespace HiddenDegree.Enumeration.Projected.Cached
open BitFamilies
open Lean Elab Term

def stripeFast : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, k =>
    let stride := 1 <<< d
    if k=d then ((1 <<< stride)-1) <<< stride
    else let l := stripeFast d k; l ||| (l <<< stride)

theorem stripeFast_eq (d k : Nat) : stripeFast d k=stripe d k := by
  induction d with
  | zero => rfl
  | succ d ih => simp [stripeFast,stripe,Nat.one_shiftLeft,ih]

elab "cachedStripes% " width:num : term =>
  return toExpr ((List.range width.getNat).map (stripeFast width.getNat))

def checked (d : Nat) (table : List Nat) :=
  (List.range d).all fun k => (table[k]?.getD 0)==stripeFast d k

def useMask (d : Nat) (table : List Nat) (k : Nat) :=
  if k<d then table[k]?.getD 0 else stripe d k

theorem useMask_eq {d table} (h : checked d table=true) (k : Nat) :
    useMask d table k=stripe d k := by
  by_cases small : k<d
  · have eq := List.all_eq_true.mp h k (List.mem_range.mpr small)
    exact (if_pos small).trans ((beq_iff_eq.mp eq).trans (stripeFast_eq d k))
  · simp [useMask,small]

def add (mask : Nat → Nat) (ε a X : Nat) :=
  if X=0 then 0 else match index ε a with
  | none => X
  | some k => (X ||| (X <<< (1 <<< k))) &&& mask k

private theorem insert_zero (d ε a : Nat) : insert d ε a 0=0 := by
  unfold insert
  split <;> simp [insertLabel]

theorem add_eq {d table} (h : checked d table=true) (ε a X : Nat) :
    add (useMask d table) ε a X=insert d ε a X := by
  by_cases zero : X=0
  · subst X; simp [add,insert_zero]
  · simp only [add,if_neg zero,insert]
    cases index ε a <;> simp [insertLabel,useMask_eq h,Nat.one_shiftLeft]

theorem insert_union (d ε a x y : Nat) :
    insert d ε a (x ||| y) = insert d ε a x ||| insert d ε a y := by
  unfold insert
  cases index ε a with
  | none => rfl
  | some k =>
    simp only [insertLabel,Nat.shiftLeft_or_distrib]
    have reorder : (x ||| y) ||| ((x <<< (2^k)) ||| (y <<< (2^k))) =
        (x ||| (x <<< (2^k))) ||| (y ||| (y <<< (2^k))) := by ac_rfl
    rw [reorder,Nat.and_distrib_right]

theorem insert_merge (d ε a : Nat) (f : Nat → Nat) (is : List Nat) :
    insert d ε a (Packed.merge f is)=Packed.merge (fun i => insert d ε a (f i)) is := by
  induction is with
  | nil => exact insert_zero ..
  | cons i rest ih => simp only [Packed.merge,insert_union,ih]

def next (mask : Nat → Nat) (ε M : Nat) (look : Nat → Nat → Nat) (b j : Nat) :=
  (if j=0 then 1 else 0) ||| add mask ε (ε+2*j) (Packed.merge (fun i =>
    if Enabled ε M i j ∧ j-i≤b then add mask ε (ε+i+j) (look (b-(j-i)) i) else 0)
    (List.range (M/2+1)))

theorem next_eq {d table} (h : checked d table=true) (ε M : Nat)
    (look : Nat → Nat → Nat) (b j : Nat) :
    next (useMask d table) ε M look b j=combine d ε M look b j := by
  simp only [next,combine,add_eq h,insert_merge]
  congr 2
  funext i
  split <;> simp_all [insert_zero]

def part (mask : Nat → Nat) (ε M : Nat) (look : Nat → Nat → Nat) (b : Nat) (js : List Nat) :=
  js.all fun j => look b j == next mask ε M look b j

theorem certify_row {d table ε M look n} (h : checked d table=true)
    (ok : part (useMask d table) ε M look n (List.range (M/2+1))=true) :
    rowCheck d ε M look n=true := by simpa only [part,rowCheck,next_eq h] using ok

theorem certify_piece {d table ε M look n js} (h : checked d table=true)
    (ok : part (useMask d table) ε M look n js=true) : piece d ε M look n js=true := by
  simpa only [part,piece,next_eq h] using ok

theorem certify_closed {d table ε M} (h : checked d table=true) (word : Nat → Nat)
    (ok : part (useMask d table) ε M (fun _ => word) (M/2) (List.range (M/2+1))=true) :
    closedCheck d ε M word=true := by simpa only [part,closedCheck,next_eq h] using ok

end HiddenDegree.Enumeration.Projected.Cached
