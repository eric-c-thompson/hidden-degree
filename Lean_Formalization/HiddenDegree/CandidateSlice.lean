import HiddenDegree.ComputedRows
import HiddenDegree.CachedTransitions
import Batteries.Tactic.OpenPrivate

/-! Bound the peak memory needed to elaborate large candidate literals. Keep
the last M/2+1 rows for the recurrence and only the requested output interval.
Every emitted literal is independently checked by the row and closure proofs. -/
namespace HiddenDegree.Enumeration.Candidates
open HiddenDegree.Enumeration.Projected Lean Elab Term
open private force from HiddenDegree.ComputedRows

def candidateSlice (ε M bMax first stop : Nat) : List (List Nat) := Id.run do
  let last := M/2
  let width := max 1 (ε+2*last-1)
  let masks := (Array.range width).map (Cached.stripeFast width)
  let mut past : Array (Array Nat) := Array.replicate (last+1) #[]
  let mut kept : Array (List Nat) := #[]
  let mut previous : Array Nat := #[]
  let mut equal := 0
  for b in [:2*bMax+2*M+3] do
    let mut row := Array.replicate (last+1) 0
    for rev in [:last+1] do
      let j := last-rev
      let mut family := if j=0 then 1 else 0
      if ε+2*j≤M ∧ (ε≠0 ∨ 0<j) then
        for i in [:last+1] do
          let cost := j-i
          if i≠j ∧ cost≤b then
            let prior := if cost=0 then row[i]! else (past[(b-cost)%(last+1)]!)[i]!
            family := family ||| force ε masks prior (ε+i+j)
      row := row.set! j (force ε masks family (ε+2*j))
    if first≤b ∧ b<stop ∧ b≤bMax then kept := kept.push row.toList
    equal := if row=previous then equal+1 else 0
    previous := row
    past := past.set! (b%(last+1)) row
    if stop≤bMax+1 ∧ stop≤b+1 then break
    if bMax≤b ∧ max 1 last≤equal then break
  if first≤bMax+1 ∧ bMax+1<stop then kept := kept.push previous.toList
  return kept.toList

elab "candidateSlice% " ε:num M:num bMax:num first:num stop:num : term =>
  return toExpr (candidateSlice ε.getNat M.getNat bMax.getNat first.getNat stop.getNat)
end HiddenDegree.Enumeration.Candidates
