import HiddenDegree.CertificateLiteral
import HiddenDegree.ProjectedCertificate

/-! Construct candidate integer tables during elaboration. The resulting
terms contain natural literals. The row and closure theorems check them
against the mathematical recurrence after elaboration. -/
namespace HiddenDegree.Enumeration.Candidates
open HiddenDegree.BitFamilies HiddenDegree.Enumeration.Projected Lean Elab Term

private def force (ε : Nat) (stripes : Array Nat) (family a : Nat) :=
  if family=0 then 0 else match index ε a with
    | none => family
    | some k => (family ||| (family <<< (2^k))) &&& stripes[k]?.getD 0

def rows (ε M bMax : Nat) : List (List Nat) := Id.run do
  let last := M/2
  let width := max 1 (ε+2*last-1)
  let stripes := (Array.range width).map (stripe width)
  let mut past : Array (Array Nat) := Array.replicate (last+1) #[]
  let mut keep : Array (List Nat) := #[]
  let mut fixed : Array Nat := #[]
  let mut equal := 0
  for b in [:2*bMax+2*M+3] do
    let mut row := Array.replicate (last+1) 0
    for rev in [:last+1] do
      let j := last-rev
      let mut fam := if j=0 then 1 else 0
      if ε+2*j≤M ∧ (ε≠0 ∨ 0<j) then
        for i in [:last+1] do
          let cost := j-i
          if i≠j ∧ cost≤b then
            let src := if cost=0 then row[i]! else (past[(b-cost)%(last+1)]!)[i]!
            fam := fam ||| force ε stripes src (ε+i+j)
      row := row.set! j (force ε stripes fam (ε+2*j))
    if b≤bMax then keep := keep.push row.toList
    equal := if row=fixed then equal+1 else 0
    fixed := row
    past := past.set! (b%(last+1)) row
    if b≥bMax ∧ equal≥max 1 last then break
  return (keep.push fixed.toList).toList

elab "computedRows% " ε:num M:num b:num : term =>
  return toExpr (rows ε.getNat M.getNat b.getNat)

end HiddenDegree.Enumeration.Candidates
