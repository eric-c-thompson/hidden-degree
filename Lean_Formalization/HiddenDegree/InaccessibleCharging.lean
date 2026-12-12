import HiddenDegree.TentWeights
import HiddenDegree.ReachableHeights

/-! Tent weight of absent sums forced by inaccessible formal heights. -/
namespace HiddenDegree.InaccessibleCharging
open Walk MidpointGraphs TentWeights
open scoped Classical
noncomputable section

def holes (A : List Nat) := (formalVertices A).toFinset \ vertices A
def absent (A : List Nat) (r : Nat) := (Finset.range (2*r+1)).filter (fun s => s∉A)
def absentOdd (A : List Nat) (r : Nat) := (absent A r).filter (fun s => s%2=1)

private theorem hole_data {A : List Nat} {m : Nat} (h : m∈holes A) :
    2*m∈A ∧ ¬Reaches A 0 m := by
  simpa [holes,mem_formalVertices,mem_vertices] using h

private theorem mixed_absent {A : List Nat} {m v : Nat} (hm : m∈holes A) (hv : Reaches A 0 v) :
    m+v∉A := by
  obtain ⟨formal,out⟩ := hole_data hm
  intro he
  exact out (.step hv formal (fun e => out (e ▸ hv)) (by simpa [Nat.add_comm] using he))

private theorem strict_height {A : List Nat} {r m : Nat} (hm : m∈holes A)
    (cap : ∀ a∈A,a≤2*r) (zero : Reaches A 0 0) (top : Reaches A 0 r) : 0<m ∧ m<r := by
  obtain ⟨formal,out⟩ := hole_data hm
  have b := cap _ formal
  have n0 : m≠0 := fun e => out (e ▸ zero)
  have nr : m≠r := fun e => out (e ▸ top)
  omega

theorem total_absent {A : List Nat} {r : Nat} (hr : OddWalkRealizable A)
    (top : 2*r∈A) (cap : ∀ a∈A,a≤2*r) :
    r*(holes A).card ≤ ∑ s∈absent A r,tent r s := by
  classical
  obtain ⟨zero,rt,_⟩ := endpoints_at_maximum hr top cap
  let U := holes A
  let P := U.image (r+·)
  have ub (m) (hm : m∈U) := strict_height hm cap zero rt
  have disj : Disjoint U P := Finset.disjoint_left.mpr (by
    intro m hm hp
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hp
    have := ub _ hm
    omega)
  have pay (m) (hm : m∈U) : tent r m + tent r (r+m)=r := by
    have := ub _ hm
    unfold tent
    omega
  have subset : U∪P ⊆ absent A r := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · have := ub _ h
      have bad := mixed_absent h zero
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa using bad⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      have := ub a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [Nat.add_comm] using mixed_absent ha rt⟩
  calc r*U.card = ∑ _m∈U,r := by simp [Nat.mul_comm]
       _ = ∑ m∈U,(tent r m + tent r (r+m)) := Finset.sum_congr rfl (fun m h => (pay m h).symm)
       _ = ∑ s∈U∪P,tent r s := by
         rw [Finset.sum_add_distrib,Finset.sum_union disj,Finset.sum_image]
         intro a _ b _ h
         exact Nat.add_left_cancel h
       _ ≤ _ := Finset.sum_le_sum_of_subset subset

private theorem choose_odd {A : List Nat} {r : Nat} (hr : OddWalkRealizable A) (top : 2*r∈A)
    (cap : ∀ a∈A,a≤2*r) (hasOdd : ∃ s∈A,s%2=1) :
    ∃ f : Nat → Nat, Set.InjOn f (holes A : Set Nat) ∧
      ∀ m∈holes A, f m ∈ absentOdd A r ∧ min m (r-m) ≤ tent r (f m) := by
  classical
  obtain ⟨zero,rt,bounded⟩ := endpoints_at_maximum hr top cap
  have ub (m) (hm : m∈holes A) := strict_height hm cap zero rt
  have pair (m) (h : m∈holes A) : m∈absent A r ∧ r+m∈absent A r := by
    have := ub m h
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa using mixed_absent h zero⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [Nat.add_comm] using mixed_absent h rt⟩⟩
  by_cases ro : r%2=1
  · let f (m : Nat) := if m%2=1 then m else r+m
    refine ⟨f,?_,?_⟩
    · intro a ha b hb eq
      have := ub a ha
      have := ub b hb
      dsimp [f] at eq
      split_ifs at eq <;> omega
    · intro m hm
      have b := ub m hm
      obtain ⟨lo,hi⟩ := pair _ hm
      dsimp [f]
      split_ifs with odd
      · exact ⟨Finset.mem_filter.mpr ⟨lo,odd⟩,by unfold tent; omega⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hi,by omega⟩,by unfold tent; omega⟩
  · obtain ⟨s,hs,os⟩ := hasOdd
    obtain ⟨x,y,hx,hy,add⟩ := ((root_component_criterion A).mp hr).2 s hs
    have exist : ∃ o,Reaches A 0 o ∧ o%2=1 := by
      by_cases ox : x%2=1
      · exact ⟨_,hx,ox⟩
      · exact ⟨_,hy,by omega⟩
    obtain ⟨o,reach,oo⟩ := exist
    have ob := bounded _ reach
    let taken (m : Nat) := ∃ e∈holes A,e%2=0 ∧ e+o=m
    let f (m : Nat) := if m%2=0 then m+o else if taken m then r+m else m
    have spare {m e : Nat} (ht : taken m) (he : e∈holes A) : e+o≠r+m := by
      obtain ⟨d,hd,_,eq⟩ := ht
      have := ub d hd
      have := ub e he
      omega
    refine ⟨f,?_,?_⟩
    · intro a ha b hb eq
      have := ub a ha
      have := ub b hb
      dsimp [f] at eq
      split_ifs at eq <;> first
        | omega
        | exact False.elim (spare ‹taken b› ha eq)
        | exact False.elim (spare ‹taken a› hb eq.symm)
        | exact False.elim (‹¬taken b› ⟨a,ha,‹a%2=0›,eq⟩)
        | exact False.elim (‹¬taken a› ⟨b,hb,‹b%2=0›,eq.symm⟩)
    · intro m hm
      have := ub m hm
      obtain ⟨lo,hi⟩ := pair _ hm
      dsimp [f]
      split_ifs with me reserve
      · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          mixed_absent hm reach⟩,by omega⟩,?_⟩
        unfold tent
        omega
      · exact ⟨Finset.mem_filter.mpr ⟨hi,by omega⟩,by unfold tent; omega⟩
      · exact ⟨Finset.mem_filter.mpr ⟨lo,by omega⟩,by unfold tent; omega⟩

theorem odd_absent {A : List Nat} {r : Nat} (hr : OddWalkRealizable A)
    (top : 2*r∈A) (cap : ∀ a∈A,a≤2*r) (hasOdd : ∃ s∈A,s%2=1) :
    (∑ m∈holes A,tent r (2*m)) ≤ 2*(∑ s∈absentOdd A r,tent r s) := by
  obtain ⟨f,inj,ok⟩ := choose_odd hr top cap hasOdd
  have point (m) (hm : m∈holes A) : tent r (2*m) ≤ 2*tent r (f m) := by
    have h := (ok m hm).2
    change min (2*m) (2*r-2*m) ≤ 2*tent r (f m)
    omega
  have sub : (holes A).image f ⊆ absentOdd A r := by
    intro s hs
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hs
    exact (ok m hm).1
  calc _ ≤ ∑ m∈holes A,2*tent r (f m) := Finset.sum_le_sum point
       _ = 2*(∑ s∈(holes A).image f,tent r s) := by rw [Finset.sum_image inj,Finset.mul_sum]
       _ ≤ _ := Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset sub)

end
end HiddenDegree.InaccessibleCharging
