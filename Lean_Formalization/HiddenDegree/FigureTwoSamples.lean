import HiddenDegree.CollapseComparison
namespace HiddenDegree.CollapseComparison
open Walk FigureTwo CollapseFamily

/-- Panel (c) records the family parameter, largest fiber label, original
minimum, and the cost of the exhibited tour after insertion. -/
def panelC : List (Nat × Nat × Nat × Nat) :=
  [(8,257,1035,515), (16,513,4107,1027), (32,1025,16395,2051),
   (64,2049,65547,4099), (128,4097,262155,8195), (256,8193,1048587,16387)]

theorem panelC_verified {q f d u : Nat} (row : (q,f,d,u) ∈ panelC) :
    ∃ hq : 0 < q, minimum (original q) (original_realizable hq) = d ∧
      f ∈ (enlarged q).map (1 + ·) ∧
      (∀ n ∈ (enlarged q).map (1 + ·), n ≤ f) ∧
      ∃ ks, OddAdmissible ks ∧ 1 + length 0 ks = u ∧
        ∀ n, n ∈ emissions 1 0 ks ↔ n = 5 ∨ n ∈ (original q).map (1 + ·) := by
  let valid (v : Nat × Nat × Nat × Nat) :=
    decide (2 ≤ v.1 ∧ 32*v.1+1 = v.2.1 ∧
      16*v.1*v.1 + (if v.1%2=1 then 16*v.1 else 0) + 11 = v.2.2.1 ∧
      64*v.1+3 = v.2.2.2)
  have check : panelC.all valid = true := by decide
  have facts : 2 ≤ q ∧ 32*q+1 = f ∧
      16*q*q + (if q%2=1 then 16*q else 0) + 11 = d ∧ 64*q+3 = u :=
    of_decide_eq_true ((List.all_eq_true.mp check) _ row)
  obtain ⟨hq,rfl,rfl,rfl⟩ := facts
  exact ⟨by omega, old_exact (by omega), (largest_actual_count (by omega : 0 < q)).1,
    (largest_actual_count (by omega : 0 < q)).2, post_insertion_actual_tour q hq⟩
end HiddenDegree.CollapseComparison
