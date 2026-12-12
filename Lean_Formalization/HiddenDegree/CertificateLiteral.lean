import Lean

/-! A term elaborator for tables of natural literals. Compact input describes
a dictionary of binary blocks and a rectangular table of dictionary indices.
The elaborated expression consists solely of lists and natural literals. -/
namespace HiddenDegree.CertificateLiteral
open Lean Elab Term

private abbrev Reader := StateT Nat (Except String)

private def digit (c : UInt8) : Except String Nat :=
  let n := c.toNat
  if 48≤n ∧ n≤57 then .ok (n-48)
  else if 97≤n ∧ n≤102 then .ok (n-87)
  else .error "invalid hexadecimal byte"

private def nextByte (text : ByteArray) : Reader Nat := do
  let p ← get
  if p+1≥text.size then throw "truncated bitmap table"
  let a ← liftM (digit text[p]!)
  let b ← liftM (digit text[p+1]!)
  set (p+2)
  return 16*a+b

private def variableNat (text : ByteArray) : Nat → Reader Nat
  | 0 => throw "oversized length in bitmap table"
  | k+1 => do
    let n ← nextByte text
    if n<128 then return n
    return (n-128)+128*(← variableNat text k)

private def idx (table : Array Nat) (n : Nat) : Reader Nat := do
  match table[n]? with
  | some x => return x
  | none => throw "invalid dictionary index"

private def decode (text : ByteArray) : Reader (List (List Nat)) := do
  let count ← variableNat text 8
  let mut dict := #[0]
  for _ in [:count] do
    let tag ← nextByte text
    if tag==0 then
      let size ← variableNat text 8
      let mut word := 0
      for i in [:size] do
        word := word ||| ((← nextByte text) <<< (8*i))
      dict := dict.push word
    else if tag==1 then
      let lo ← idx dict (← variableNat text 8)
      let hi ← idx dict (← variableNat text 8)
      let shift ← variableNat text 8
      dict := dict.push (lo ||| (hi <<< shift))
    else throw "invalid dictionary tag"
  let rows ← variableNat text 8
  let cols ← variableNat text 8
  let mut result := #[]
  for _ in [:rows] do
    let mut row := #[]
    for _ in [:cols] do
      row := row.push (← idx dict (← variableNat text 8))
    result := result.push row.toList
  if (← get) != text.size then throw "trailing bitmap table input"
  return result.toList

elab "maskRows% " data:str : term => do
  match (decode data.getString.toUTF8).run' 0 with
  | .error msg => throwError "{msg}"
  | .ok rows => return toExpr rows

end HiddenDegree.CertificateLiteral
