import HiddenDegree.FiniteCutSmall
namespace HiddenDegree.FiniteCutUpper
open Walk CutWitnessCertificate CutTableWitnesses

/-- Actual attainable maxima in the two columns. The two attaining sets
may differ. Each witness has the prescribed greatest reachable height. -/
def ExactRow (r t p : Nat) : Prop :=
  (∀ (A : Finset Nat), OddWalkRealizable A.toList → Reaches A.toList 0 r →
    (∀ x,Reaches A.toList 0 x → x≤r) →
    independentWitnessCost A.toList≤t ∧ ∀ j<r,crossingMultiplicity A.toList j≤p) ∧
  (∃ A : List Nat,Geometry r A ∧ independentWitnessCost A=t) ∧
  ∃ C : List Nat,Geometry r C ∧ ∃ j<r,crossingMultiplicity C j=p

theorem exact_of_upper {row : Row} (member : row∈table)
    (upper : ∀ (A : Finset Nat), OddWalkRealizable A.toList → Reaches A.toList 0 row.r →
      (∀ x,Reaches A.toList 0 x → x≤row.r) →
      independentWitnessCost A.toList≤row.total ∧ ∀ j<row.r,crossingMultiplicity A.toList j≤row.peak) :
    ExactRow row.r row.total row.peak := by
  obtain ⟨a,c,t,j,p,_⟩ := mathematical_values row member
  exact ⟨upper,⟨_,a,t⟩,_,c,_,j,p⟩

end HiddenDegree.FiniteCutUpper
