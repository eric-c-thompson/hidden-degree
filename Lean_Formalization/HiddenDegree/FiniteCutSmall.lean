import HiddenDegree.FiniteCutUpper
import HiddenDegree.CutTableWitnesses

namespace HiddenDegree.FiniteCutUpper
open Walk CutTableWitnesses CutWitnessCertificate
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem radius_one : check 1 1 1=true := by decide +kernel
theorem radius_two : check 2 2 1=true := by decide +kernel
theorem radius_three : check 3 4 2=true := by decide +kernel
theorem radius_four : check 4 8 2=true := by decide +kernel
theorem radius_five : check 5 10 3=true := by decide +kernel
theorem radius_six : check 6 18 3=true := by decide +kernel
theorem radius_seven : check 7 20 4=true := by decide +kernel

theorem first_seven (i : Nat) (hi : i<7) :
    ∃ row∈table, row.r=i+1 ∧
      (∀ (A : Finset Nat),OddWalkRealizable A.toList → Reaches A.toList 0 row.r →
        (∀ x,Reaches A.toList 0 x → x≤row.r) →
        independentWitnessCost A.toList≤row.total ∧ ∀ j<row.r,crossingMultiplicity A.toList j≤row.peak) ∧
      independentWitnessCost (labels row.r row.sumWitness.mask)=row.total ∧
      crossingMultiplicity (labels row.r row.cutWitness.mask) row.cut=row.peak := by
  have finish {row : Row} (mem : row∈table) (eq : row.r=i+1) (ok : check row.r row.total row.peak=true) :
      ∃ row∈table,row.r=i+1 ∧ (∀ (A : Finset Nat),OddWalkRealizable A.toList → Reaches A.toList 0 row.r →
        (∀ x,Reaches A.toList 0 x → x≤row.r) →
        independentWitnessCost A.toList≤row.total ∧ ∀ j<row.r,crossingMultiplicity A.toList j≤row.peak) ∧
      independentWitnessCost (labels row.r row.sumWitness.mask)=row.total ∧
      crossingMultiplicity (labels row.r row.cutWitness.mask) row.cut=row.peak := by
    have attain := mathematical_values row mem
    exact ⟨row,mem,eq,fun _ hr hit bound => universal ok hr hit bound,attain.2.2.1,attain.2.2.2.2.1⟩
  interval_cases i
  · exact finish (row := row_1) (by simp [table]) rfl radius_one
  · exact finish (row := row_2) (by simp [table]) rfl radius_two
  · exact finish (row := row_3) (by simp [table]) rfl radius_three
  · exact finish (row := row_4) (by simp [table]) rfl radius_four
  · exact finish (row := row_5) (by simp [table]) rfl radius_five
  · exact finish (row := row_6) (by simp [table]) rfl radius_six
  · exact finish (row := row_7) (by simp [table]) rfl radius_seven
end HiddenDegree.FiniteCutUpper
