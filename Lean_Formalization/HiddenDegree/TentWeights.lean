import HiddenDegree.RoutingUpper
import HiddenDegree.PolynomialConsequences

/-! Tent weights and the witness bill when every formal height is reachable. -/
namespace HiddenDegree.TentWeights
open Walk
noncomputable section

def tent (r a : Nat) := min a (2*r-a)
def AllReachable (A : List Nat) : Prop := ∀ x, 2*x∈A → Reaches A 0 x

theorem loss {r x y : Nat} (order : x≤y) (bound : y≤r) :
    tent r (x+y) - (y-x) = 2*min x (r-y) := by unfold tent; omega

theorem cost_le_tent {A : List Nat} {r a : Nat} (hr : OddWalkRealizable A)
    (cap : ∀ n∈A,n≤2*r) (ha : a∈A) : witnessCost A a ≤ tent r a := by
  obtain ⟨x,y,hx,hy,sum,cost⟩ := witnessCost_attained hr ha
  have := cap _ hx.formal
  have := cap _ hy.formal
  unfold distance at cost
  unfold tent
  omega

theorem even_cost_zero {A : List Nat} (all : AllReachable A) {a : Nat} (ha : a∈A) (even : a%2=0) :
    witnessCost A a=0 := by
  have eq : 2*(a/2)=a := by omega
  have h := witnessCost_double (all (a/2) (by rwa [eq]))
  rwa [eq] at h

theorem odd_tent_sum (r : Nat) :
    (∑ i∈Finset.range r,tent r (2*i+1)) = (r*r+1)/2 := by
  induction r using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more r ih _ =>
    have inner (i) (hi : i∈Finset.range r) : tent (r+2) (2*(i+1)+1)=tent r (2*i+1)+2 := by
      have := Finset.mem_range.mp hi
      unfold tent
      omega
    rw [Finset.sum_range_succ,Finset.sum_range_succ']
    have ends : tent (r+2) 1 = 1 ∧ tent (r+2) (2*(r+1)+1)=1 := by unfold tent; omega
    simp only [Nat.mul_zero,Nat.zero_add,ends.1,ends.2]
    rw [Finset.sum_congr rfl inner,Finset.sum_add_distrib,ih]
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
    have sq : (r+2)*(r+2) = r*r+4*r+4 := by ring
    omega

theorem all_tent_sum (r : Nat) : (∑ a∈Finset.range (2*r+1),tent r a)=r*r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have len : 2*(r+1)+1=(2*r+1)+1+1 := by omega
    rw [len,Finset.sum_range_succ,Finset.sum_range_succ']
    have inner (i) (hi : i∈Finset.range (2*r+1)) : tent (r+1) (i+1)=tent r i+1 := by
      have := Finset.mem_range.mp hi
      unfold tent
      omega
    rw [Finset.sum_congr rfl inner,Finset.sum_add_distrib,ih]
    have ends : tent (r+1) 0 = 0 ∧ tent (r+1) (2*r+1+1)=0 := by unfold tent; omega
    simp [ends,Nat.add_mul,Nat.mul_add]
    omega

theorem reachable_bill_upper {A : List Nat} {r : Nat} (hr : OddWalkRealizable A)
    (cap : ∀ a∈A,a≤2*r) (all : AllReachable A) : independentWitnessCost A ≤ (r*r+1)/2 := by
  classical
  let O := A.toFinset.filter (fun a => a%2=1)
  have inc : O ⊆ A.toFinset := Finset.filter_subset _ _
  have odd (a) (h : a∈O) : a%2=1 := (Finset.mem_filter.mp h).2
  have bill : independentWitnessCost A = ∑ a∈O,witnessCost A a := by
    rw [independentWitnessCost,Walk.bill,Finset.sum_map_toList]
    symm
    apply Finset.sum_subset inc
    intro a ha out
    apply even_cost_zero all (List.mem_toFinset.mp ha)
    have : a%2 ≠ 1 := fun e => out (Finset.mem_filter.mpr ⟨ha,e⟩)
    omega
  let odds := (Finset.range r).image (fun i => 2*i+1)
  have sub : O ⊆ odds := by
    intro a ha
    have := odd a ha
    have := cap a (List.mem_toFinset.mp (inc ha))
    exact Finset.mem_image.mpr ⟨a/2,Finset.mem_range.mpr (by omega),by omega⟩
  rw [bill,← odd_tent_sum r]
  calc _ ≤ ∑ a∈O,tent r a := Finset.sum_le_sum (fun a h => cost_le_tent hr cap (List.mem_toFinset.mp (inc h)))
       _ ≤ ∑ a∈odds,tent r a := Finset.sum_le_sum_of_subset sub
       _ = _ := Finset.sum_image (by intro x _ y _ eq; change 2*x+1=2*y+1 at eq; omega)

end
end HiddenDegree.TentWeights
