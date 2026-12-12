import HiddenDegree.CutChoiceBounds

namespace HiddenDegree.CutChoiceCheck
open Walk MidpointGraphs InaccessibleCharging ShortestCutPairs CutParallelGates
open CutChoiceColumns CutChoiceBounds CutParallelCoverage CutParallelTally

def refinedCheck (r w h d t p : Nat) (bs : List Block) :=
  let mask := CutChoiceColumns.top d bs
  let v := fun x => pack (2^d) (vertex r w h d x) bs
  let u := fun x => pack (2^d) (selected d x) bs
  let allow := fun x => pack (2^d) (permitted d x) bs
  excess r mask t p (refined mask r v u allow)

def ValidBlock (r w h t p : Nat) : Prop :=
  ∀ (A : List Nat),OddWalkRealizable A → (∀ x,Reaches A 0 x → x≤r) →
    ∀ i<2^w,V r ((h <<< w) ||| i)=vertices A →
    independentWitnessCost A≤t ∧ ∀ j<r,crossingMultiplicity A j≤p

/-- The first equality certifies coverage of the entire coarse search.
The second check covers all choices at every listed height simultaneously.
A missing height in a choice list can only increase the computed bound. -/
theorem certify {r w h d t p : Nat} {bs : List Block}
    (allRows : flagged r w h t p=exceptional (bs.map Prod.fst))
    (size : ∀ b∈bs,b.2.length≤d) (ok : refinedCheck r w h d t p bs=0) :
    ValidBlock r w h t p := by
  intro A real cap i hi eq
  cases check : (flagged r w h t p).testBit i with
  | false =>
    obtain ⟨cost,cuts⟩ := passes hi check
    rw [eq] at cost cuts
    exact ⟨(price_le real cap).trans cost,fun j hj => (crossing_le real cap j).trans (cuts j hj)⟩
  | true =>
    rw [allRows] at check
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp ((exceptional_iff _ _).mp check)
    obtain ⟨k,on,nodes,chosen,allow⟩ :=
      columns (r := r) (w := w) (h := h) mem (size b mem) (holes A)
    rw [eq] at nodes
    exact bound_both real cap on (retains real cap on nodes chosen allow) ok

theorem all_sets {r w t p : Nat} (checked : ∀ h<2^(r-1-w),ValidBlock r w h t p)
    (A : Finset Nat) (real : OddWalkRealizable A.toList) (hit : Reaches A.toList 0 r)
    (cap : ∀ x,Reaches A.toList 0 x → x≤r) :
    independentWitnessCost A.toList≤t ∧ ∀ j<r,crossingMultiplicity A.toList j≤p := by
  have root : 0∈vertices A.toList :=
    mem_vertices.mpr (.refl (by simpa using ((root_component_criterion _).mp real).1))
  have high : r∈vertices A.toList := mem_vertices.mpr hit
  obtain ⟨h,hh,i,hi,eq⟩ := cover (d := w) root high (fun x hx => cap x (mem_vertices.mp hx))
  exact checked h hh _ real cap i hi eq

end HiddenDegree.CutChoiceCheck
