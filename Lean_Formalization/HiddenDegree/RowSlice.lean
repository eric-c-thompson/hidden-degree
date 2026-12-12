import HiddenDegree.ComputedRows
import Batteries.Tactic.OpenPrivate

/-! Generate a slice of the cap-26 candidate data at a time. Only the last
fourteen rows and the requested output are kept. No generator invariant
is trusted by the checking theorems. -/
namespace HiddenDegree.Enumeration.Candidates
open HiddenDegree.BitFamilies HiddenDegree.Enumeration.Projected Lean Elab Term
open private force from HiddenDegree.ComputedRows

def slice26 (lo hi : Nat) : List (List Nat) := Id.run do
  let stripes := (Array.range 25).map (stripe 25)
  let mut past : Array (Array Nat) := Array.replicate 14 #[]
  let mut keep : Array (List Nat) := #[]
  let mut fixed : Array Nat := #[]
  let mut equal := 0
  for b in [:163] do
    let mut row := Array.replicate 14 0
    for rev in [:14] do
      let j := 13-rev
      let mut fam := if j=0 then 1 else 0
      if 0<j then
        for i in [:14] do
          let cost := j-i
          if i≠j ∧ cost≤b then
            let src := if cost=0 then row[i]! else (past[(b-cost)%14]!)[i]!
            fam := fam ||| force 0 stripes src (i+j)
      row := row.set! j (force 0 stripes fam (2*j))
    if lo≤b ∧ b<hi ∧ b≤54 then keep := keep.push row.toList
    equal := if row=fixed then equal+1 else 0
    fixed := row
    past := past.set! (b%14) row
    if hi≤55 ∧ b+1≥hi then break
    if b≥54 ∧ equal≥13 then break
  if hi>55 then keep := keep.push fixed.toList
  return keep.toList

elab "slice26% " lo:num hi:num : term =>
  return toExpr (slice26 lo.getNat hi.getNat)

end HiddenDegree.Enumeration.Candidates
