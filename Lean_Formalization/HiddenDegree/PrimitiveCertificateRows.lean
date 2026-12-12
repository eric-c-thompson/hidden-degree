import HiddenDegree.PrimitiveChecksSmall
import HiddenDegree.PrimitiveChecksMedium
import HiddenDegree.PrimitiveChecks11
import HiddenDegree.PrimitiveCertificateTree
namespace HiddenDegree.PrimitiveCertificateTree
open Walk FigureTwo CollapseFamily PolynomialFibers PolynomialBounds PolynomialConsequences
open private degree_congr from HiddenDegree.PolynomialConsequences

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem checked_range {q : Nat} (lo : 0<q) (hi : q≤11) : Checks q ∧ TourChecks q := by
  interval_cases q
  · exact ⟨tree_1,tour_1⟩
  · exact ⟨tree_2,tour_2⟩
  · exact ⟨tree_3,tour_3⟩
  · exact ⟨tree_4,tour_4⟩
  · exact ⟨tree_5,tour_5⟩
  · exact ⟨tree_6,tour_6⟩
  · exact ⟨tree_7,tour_7⟩
  · exact ⟨tree_8,tour_8⟩
  · exact ⟨tree_9,tour_9⟩
  · exact ⟨tree_10,tour_10⟩
  · exact ⟨tree_11,tour_11⟩

theorem supplementary_tree {q : Nat} (lo : 0<q) (hi : q≤11) :
    (graph q).IsTree ∧ emitted q=(enlarged q).toFinset ∧ cost q≤40*(2*q)+64 ∧
    OddAdmissible (tour q) ∧ Walk.length 0 (tour q)=2*cost q ∧
    (emissions 0 0 (tour q)).toFinset=(enlarged q).toFinset := by
  obtain ⟨tree,tour⟩ := checked_range lo hi
  exact ⟨tree_of_check tree,tree.2.2.2.1,tree.2.2.2.2,tour.1,tour.2.2,tour.2.1⟩

theorem supplementary_degrees {q : Nat} (lo : 0<q) (hi : q≤3) :
    ∃ inserted : Realizable (insert 5 (originalSpectrum q)), ∃ he : Realizable (entrySpectrum q),
      minimumDegree (originalSpectrum q) (original_real lo)=11+8*(2*q*q+2*q*(q%2)) ∧
      minimumDegree _ inserted≤1+2*cost q ∧ minimumDegree _ he≤minimumDegree _ inserted+11 := by
  have ok := (checked_range lo (by omega)).2
  obtain ⟨he,shadow⟩ := entry_comparison (representation ok)
  have h := odd_spectrum_realizable (representation ok)
  have equality := enlarged_is_insert q
  let inserted : Realizable (insert 5 (originalSpectrum q)) := equality ▸ h
  have agree : minimumDegree _ h=minimumDegree _ inserted :=
    degree_congr equality h inserted
  refine ⟨inserted,he,?_,agree ▸ inserted_degree ok,agree ▸ shadow⟩
  rw [original_degree lo]
  interval_cases q <;> decide

end HiddenDegree.PrimitiveCertificateTree
