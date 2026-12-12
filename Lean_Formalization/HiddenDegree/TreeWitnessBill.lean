import HiddenDegree.DoubledTreeBill
import HiddenDegree.TentWeights

namespace HiddenDegree.TreeWitnessBill
open Walk MidpointGraphs DoubledTreeBill TentWeights
open scoped Classical
noncomputable section

private theorem parity_split (f : Nat → Nat) (r : Nat) :
    (∑ a∈Finset.range (2*r+1), f a) =
      f 0 + ∑ i∈Finset.range r, (f (2*(i+1))+f (2*i+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1)+1=(2*r+1)+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      ih,Finset.sum_range_succ]
    rw [show 2*r+1+1=2*(r+1) by omega]
    omega

set_option maxHeartbeats 600000 in
theorem combined {r : Nat} {A : List Nat} (real : OddWalkRealizable A)
    (cap : ∀ a∈A,a≤2*r) (root : vertices A) (zero : root.val=0) :
    (∑ x∈Finset.univ.erase root,max x.val (r-x.val)) + independentWitnessCost A ≤
      vertexSum r + (r*r+1)/2 := by
  classical
  let f (a : Nat) := if a∈A then witnessCost A a else 0
  let parent (a : Nat) := if a∈vertices A then max a (r-a) else 0
  let S := (Finset.univ : Finset (vertices A)).erase root
  have positive {x : vertices A} (hx : x∈S) : 0<x.val := by
    by_contra! bad
    exact (Finset.mem_erase.mp hx).1 (Subtype.ext (by omega))
  have bounded (x : vertices A) : x.val≤r := by
    have := cap _ (mem_vertices.mp x.property).formal
    omega
  have img : S.image (fun x => x.val-1) ⊆ Finset.range r := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have := positive hx
    have := bounded x
    exact Finset.mem_range.mpr (by omega)
  have inj : Set.InjOn (fun x : vertices A => x.val-1) (S : Set (vertices A)) := by
    intro x hx y hy eq
    have := positive hx
    have := positive hy
    change x.val-1=y.val-1 at eq
    exact Subtype.ext (by omega)
  have pc : (∑ x∈S,max x.val (r-x.val)) ≤ ∑ i∈Finset.range r,parent (i+1) := by
    calc
      _ = ∑ x∈S,parent (x.val-1+1) := by
        apply Finset.sum_congr rfl
        intro x hx
        have := positive hx
        simp [show x.val-1+1=x.val by omega,parent,x.property]
      _ = ∑ i∈S.image (fun x => x.val-1),parent (i+1) :=
        (Finset.sum_image (f := fun i : Nat => parent (i+1)) inj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset img
  have sub : A.toFinset ⊆ Finset.range (2*r+1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (cap a (List.mem_toFinset.mp ha)))
  have bill : independentWitnessCost A = ∑ a∈Finset.range (2*r+1), f a := by
    rw [independentWitnessCost,Walk.bill,Finset.sum_map_toList]
    calc
      _ = ∑ a∈A.toFinset, f a := Finset.sum_congr rfl (fun a ha => by simp [f,List.mem_toFinset.mp ha])
      _ = _ := Finset.sum_subset sub (by intro a _ ha; simp_all [f])
  have rz := mem_vertices.mp root.property
  rw [zero] at rz
  have fzero : f 0=0 := by simpa [f,rz.formal] using witnessCost_double rz
  have pair (i : Nat) : parent (i+1)+f (2*(i+1)) ≤ charge r (i+1) := by
    by_cases h : i+1∈vertices A
    · have reach := mem_vertices.mp h
      rw [show parent (i+1)=max (i+1) (r-(i+1)) by simp [parent,h],
        show f (2*(i+1))=0 by simp [f,reach.formal,witnessCost_double reach],Nat.add_zero]
      exact le_max_left _ _
    · simp only [parent,if_neg h,Nat.zero_add]
      by_cases ha : 2*(i+1) ∈ A
      · have upper := cost_le_tent real cap ha
        unfold tent at upper
        simp only [f,if_pos ha,charge]
        omega
      · simp [f,ha]
  have odd (i : Nat) : f (2*i+1) ≤ tent r (2*i+1) := by
    by_cases ha : 2*i+1∈A
    · simpa [f,ha] using cost_le_tent real cap ha
    · simp [f,ha]
  rw [bill,parity_split,fzero,Nat.zero_add,← odd_tent_sum]
  change (∑ x∈S,_) + _ ≤ (∑ i∈Finset.range r,charge r (i+1)) + _
  apply (Nat.add_le_add_right pc _).trans
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have := pair i
  have := odd i
  omega

end
end HiddenDegree.TreeWitnessBill
