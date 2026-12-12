import HiddenDegree.CollapseEuler
import Mathlib.Data.Nat.Lattice

/-! Nonvacuity and asymptotic comparison of the two minima in the walk
problem. All label sets in this module use odd normalization. -/
namespace HiddenDegree.CollapseComparison
open Walk FigureTwo CollapseFamily

theorem original_realizable {q : Nat} (hq : 0 < q) : OddWalkRealizable (original q) := by
  apply (root_component_criterion _).mpr
  refine ⟨(mem_original ..).mpr (by omega), ?_⟩
  intro a ha
  have pick (x y : Nat)
      (hx : x = 0 ∨ x = 5 ∨ x = 16*q ∨ (x%16=8 ∧ x<16*q))
      (hy : y = 0 ∨ y = 5 ∨ y = 16*q ∨ (y%16=8 ∧ y<16*q))
      (e : x+y=a) : ∃ x y, Reaches (original q) 0 x ∧ Reaches (original q) 0 y ∧ x+y=a :=
    ⟨x, y, (original_component hq x).mpr ((mem_core ..).mpr hx),
      (original_component hq y).mpr ((mem_core ..).mpr hy), e⟩
  rcases (mem_original ..).mp ha with e | e | e | e | e | e
  · exact pick 0 5 (by omega) (by omega) (by omega)
  · exact pick 5 5 (by omega) (by omega) (by omega)
  · exact pick 0 0 (by omega) (by omega) (by omega)
  · exact pick (16*q) (16*q) (by omega) (by omega) (by omega)
  · exact pick (a/2) (a/2) (by omega) (by omega) (by omega)
  · by_cases h : a < 16*q
    · exact pick 0 a (by omega) (by omega) (by omega)
    · exact pick (a-16*q) (16*q) (by omega) (by omega) (by omega)

theorem enlarged_realizable {q : Nat} (hq : 2 ≤ q) : OddWalkRealizable (enlarged q) := by
  obtain ⟨ks, ha, _, hs⟩ := post_insertion_tour q hq
  exact ⟨ks, ha, hs⟩

def walkCosts (A : List Nat) : Set Nat :=
  {d | ∃ ks, OddAdmissible ks ∧ 1+length 0 ks=d ∧ ∀ n, n ∈ emissions 0 0 ks ↔ n ∈ A}

noncomputable def minimum (A : List Nat) (_ : OddWalkRealizable A) : Nat := sInf (walkCosts A)

theorem minimum_attained {A : List Nat} (hr : OddWalkRealizable A) :
    minimum A hr ∈ walkCosts A := by
  obtain ⟨ks,ha,hs⟩ := hr
  exact Nat.sInf_mem ⟨_,ks,ha,rfl,hs⟩

theorem old_lower {q : Nat} (hq : 0 < q) :
    16*q*q+11 ≤ minimum (original q) (original_realizable hq) := by
  obtain ⟨ks, ha, hd, hs⟩ := minimum_attained (original_realizable hq)
  have := CollapseLower.before_quadratic hq ks ha hs
  omega

/-- The exact original minimum of one plus walk length, for both parities of
the family parameter. The extra trip in the odd case costs 16q. -/
theorem old_exact {q : Nat} (hq : 0 < q) :
    minimum (original q) (original_realizable hq) =
      16*q*q + (if q%2=1 then 16*q else 0) + 11 := by
  by_cases odd : q%2=1
  · rw [if_pos odd]
    obtain ⟨n, rfl⟩ : ∃ n, q=2*n+1 := ⟨q/2, by omega⟩
    apply Nat.le_antisymm
    · obtain ⟨ks,ha,hs,hc⟩ := CollapseEuler.before_odd_parameter n
      exact Nat.sInf_le (s := walkCosts (original (2*n+1))) ⟨ks,ha,hc,hs⟩
    · obtain ⟨ks,ha,hc,hs⟩ := minimum_attained (original_realizable hq)
      have := CollapseEuler.before_odd_lower hq odd ks ha hs
      omega
  · rw [if_neg odd, Nat.add_zero]
    obtain ⟨n, rfl⟩ : ∃ n, q=2*n := ⟨q/2, by omega⟩
    apply Nat.le_antisymm _ (old_lower hq)
    obtain ⟨ks,ha,hs,hc⟩ := CollapseEuler.before_even_parameter n (by omega)
    exact Nat.sInf_le (s := walkCosts (original (2*n))) ⟨ks,ha,hc,hs⟩

theorem new_upper {q : Nat} (hq : 2 ≤ q) :
    minimum (enlarged q) (enlarged_realizable hq) ≤ 64*q+3 :=
  Nat.sInf_le (s := walkCosts (enlarged q)) (post_insertion_tour q hq)

theorem start_le_cost_end (h : Nat) (ks : List Nat) : h ≤ length h ks + endpoint h ks := by
  induction ks generalizing h with
  | nil => simp [length, endpoint]
  | cons k ks ih => have := ih k; simp only [length, distance, endpoint]; omega

theorem label_le_travel (h : Nat) (ks : List Nat) {a : Nat} (hm : a ∈ emissions 0 h ks) :
    a ≤ length h ks + h + endpoint h ks := by
  induction ks generalizing h with
  | nil => simp [emissions] at hm; simp [length, endpoint]; omega
  | cons k ks ih =>
    have := start_le_cost_end k ks
    simp only [emissions, List.mem_cons, Nat.zero_add] at hm
    simp only [length, distance, endpoint]
    rcases hm with eq | eq | ht
    · omega
    · omega
    · have := ih k ht; omega

theorem new_lower {q : Nat} (hq : 2 ≤ q) :
    32*q+1 ≤ minimum (enlarged q) (enlarged_realizable hq) := by
  obtain ⟨ks,ha,hd,hs⟩ := minimum_attained (enlarged_realizable hq)
  have ht : endpoint 0 ks = 0 := ha
  have label : 32*q ∈ enlarged q :=
    List.mem_cons_of_mem _ ((mem_original ..).mpr (by omega))
  have := label_le_travel 0 ks ((hs _).mpr label)
  omega

/-- An explicit modulus for the ratio tending to zero. For each integer K>0,
the new minimum is at most 1/K of the original once q ≥ max(2,5K). -/
theorem relative_collapse {K q : Nat} (hq : 2 ≤ q) (hK : 5*K ≤ q) :
    K * minimum (enlarged q) (enlarged_realizable hq) ≤
      minimum (original q) (original_realizable (by omega)) := by
  calc
    _ ≤ K*(64*q+3) := Nat.mul_le_mul_left K (new_upper hq)
    _ ≤ K*(80*q) := Nat.mul_le_mul_left K (by omega)
    _ = (5*K)*(16*q) := by
      rw [show 80*q=5*(16*q) by omega]; ac_rfl
    _ ≤ q*(16*q) := Nat.mul_le_mul_right (16*q) hK
    _ = 16*q*q := by ac_rfl
    _ ≤ 16*q*q+11 := by omega
    _ ≤ _ := old_lower (by omega)

end HiddenDegree.CollapseComparison
