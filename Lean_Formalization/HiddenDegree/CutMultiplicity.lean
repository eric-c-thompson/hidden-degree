import HiddenDegree.CompulsoryCrossings
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The gap-count identity in Section 3. Each normalized label is counted
once at every integer cut crossed by its smallest representing interval. -/

namespace HiddenDegree.Walk

noncomputable section

def witnessLeft (A : List Nat) (a : Nat) := (a - witnessCost A a) / 2
def witnessRight (A : List Nat) (a : Nat) := (a + witnessCost A a) / 2

theorem shortest_witness_endpoints {A : List Nat} (hr : OddWalkRealizable A)
    {a : Nat} (ha : a ∈ A) :
    Reaches A 0 (witnessLeft A a) ∧ Reaches A 0 (witnessRight A a) ∧
    witnessLeft A a ≤ witnessRight A a ∧ witnessLeft A a + witnessRight A a = a ∧
    witnessRight A a - witnessLeft A a = witnessCost A a := by
  obtain ⟨x,y,hx,hy,hs,hd⟩ := witnessCost_attained hr ha
  unfold distance at hd
  unfold witnessLeft witnessRight
  rcases le_total x y with h | h
  · have hl : (a - witnessCost A a) / 2 = x := by omega
    have hu : (a + witnessCost A a) / 2 = y := by omega
    rw [hl,hu]
    exact ⟨hx,hy,h,hs,by omega⟩
  · have hl : (a - witnessCost A a) / 2 = y := by omega
    have hu : (a + witnessCost A a) / 2 = x := by omega
    rw [hl,hu]
    exact ⟨hy,hx,h,by omega,by omega⟩

def crossingMultiplicity (A : List Nat) (j : Nat) :=
  (A.toFinset.filter (fun a => witnessLeft A a ≤ j ∧ j < witnessRight A a)).card

theorem independentWitnessCost_eq_sum_crossings (A : List Nat) (hr : OddWalkRealizable A)
    (r : Nat) (cap : ∀ a ∈ A, a ≤ 2*r) :
    independentWitnessCost A = ∑ j ∈ Finset.range r, crossingMultiplicity A j := by
  classical
  rw [independentWitnessCost, bill, Finset.sum_map_toList]
  simp only [crossingMultiplicity,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have h := shortest_witness_endpoints hr (List.mem_toFinset.mp ha)
  have upper : witnessRight A a ≤ r := by
    have bound := cap _ h.2.1.formal
    omega
  have eq : (Finset.range r).filter (fun j => witnessLeft A a ≤ j ∧ j < witnessRight A a) =
      Finset.Ico (witnessLeft A a) (witnessRight A a) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [← Finset.card_filter,eq,Nat.card_Ico]
  exact h.2.2.2.2.symm

end
end HiddenDegree.Walk
