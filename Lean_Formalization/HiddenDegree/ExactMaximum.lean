import HiddenDegree.MissingDegrees
import HiddenDegree.SuccessiveCaps
import HiddenDegree.EmptyCap

namespace HiddenDegree.Enumeration.Projected
open PolynomialFibers
noncomputable section

def atMaximum (ε M : Nat) := (paritySpectra ε M).filter (fun S => M∈S)

theorem wrong_parity {M ε : Nat} (init : ε≤M) (low : peak ε M<M) : atMaximum ε M=∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro S hit
  obtain ⟨mem,top⟩ := Finset.mem_filter.mp hit
  obtain ⟨h,par⟩ := Finset.mem_filter.mp mem
  obtain ⟨sub,r⟩ := (mem_cappedSpectra ..).mp h
  have cap (a) (ha : a∈S) : a≤M := by have := Finset.mem_range.mp (sub ha); omega
  exact (not_lt.mpr (previous_support r par cap init le_rfl M top)) low

theorem strict_peak {M ε : Nat} (pos : 0<M) (bit : ε≤1) (low : peak (1-ε) M<M)
    (rise : extremalDegree (M-1)<extremalDegree M) :
    ClassMaximum (atMaximum ε M) (extremalDegree M) := by
  refine ⟨?_,by omega,?_⟩
  · intro S hit r
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).1
    exact minimumDegree_le_extremalDegree r ((mem_cappedSpectra ..).mp h).1
  intro _
  obtain ⟨S,mem,r,deg⟩ := extremalDegree_attained pos
  have sub := ((mem_cappedSpectra ..).mp mem).1
  have top : M∈S := by
    by_contra no
    have cap : S ⊆ Finset.range (M-1+1) := by
      intro a ha
      have lim := Finset.mem_range.mp (sub ha)
      have ne : a≠M := by rintro rfl; exact no ha
      exact Finset.mem_range.mpr (by omega)
    have := minimumDegree_le_extremalDegree r cap
    omega
  have par : parityOf S=ε := by
    by_contra diff
    have bound : parityOf S≤1 := by unfold parityOf; split <;> decide
    have h : S∈atMaximum (1-ε) M :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,by omega⟩,top⟩
    rw [wrong_parity (by omega) low] at h
    exact Finset.notMem_empty _ h
  exact ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,par⟩,top⟩,r,deg.symm⟩

theorem missing_at_odd {M : Nat} (low : peak 0 M<M) : missingOne M=∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro S h
  obtain ⟨mem,top,_⟩ := Finset.mem_filter.mp h
  have hit : S∈atMaximum 0 M :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,missing_even h⟩,top⟩
  rw [wrong_parity (Nat.zero_le _) low] at hit
  exact Finset.notMem_empty _ hit

/-- Columns in the order of the supplied enumeration.csv file. -/
def CsvRow (M odd even without count D : Nat) :=
  ClassMaximum (atMaximum 1 M) odd ∧ ClassMaximum (atMaximum 0 M) even ∧
  ClassMaximum (missingOne M) without ∧ (missingOne M).card=count ∧ extremalDegree M=D

theorem csv_odd {M v : Nat} (pos : 0<M) (low : peak 0 M<M)
    (eq : extremalDegree M=v) (rise : extremalDegree (M-1)<v) :
    CsvRow M v 0 0 0 v := by
  have a := strict_peak (ε := 1) pos (by decide) low (rise.trans_eq eq.symm)
  rw [eq] at a
  unfold CsvRow
  rw [wrong_parity (Nat.zero_le _) low,missing_at_odd low]
  exact ⟨a,empty_class,empty_class,rfl,eq⟩

theorem csv_even {M v w n : Nat} (pos : 0<M) (low : peak 1 M<M)
    (eq : extremalDegree M=v) (rise : extremalDegree (M-1)<v)
    (opt : ClassMaximum (missingOne M) w) (card : (missingOne M).card=n) :
    CsvRow M 0 v w n v := by
  have a := strict_peak (ε := 0) pos (by decide) low (rise.trans_eq eq.symm)
  rw [eq] at a
  unfold CsvRow
  rw [wrong_parity pos low]
  exact ⟨empty_class,a,opt,card,eq⟩

end
end HiddenDegree.Enumeration.Projected
