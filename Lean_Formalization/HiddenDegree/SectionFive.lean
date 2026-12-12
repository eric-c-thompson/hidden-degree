import HiddenDegree.CensusLarge
import HiddenDegree.ParityWitness
import HiddenDegree.MaskShortestPaths

/-! The first exceptional parameter, both analytic witnesses and the two
rows of the table in Section 5. The proof uses the individual polynomial
extrema from the exact-maximum census. -/
namespace HiddenDegree.Enumeration
open PolynomialFibers PolynomialConsequences ExtremalWitnesses

theorem first_exception :
    IsLeast {r : Nat | 1≤r ∧ extremalDegree (2*r)≠extremalDegree (2*r-1)+1} 13 := by
  refine ⟨⟨by decide,failure_at_thirteen⟩,?_⟩
  rintro r ⟨pos,exception⟩
  by_contra h
  exact exception (parity_before_failure pos (by omega))

theorem simultaneous_extremizers :
    (oddCounts.toFinset∈cappedSpectra 25 ∧
      ∃ h : Realizable oddCounts.toFinset, minimumDegree _ h=extremalDegree 25) ∧
    (evenCounts.toFinset∈cappedSpectra 26 ∧
      ∃ h : Realizable evenCounts.toFinset, minimumDegree _ h=extremalDegree 26) := by
  obtain ⟨h,d⟩ := fixed_witness_degrees.1
  exact ⟨⟨(mem_cappedSpectra ..).mpr ⟨by decide,h⟩,h,d.trans Projected.CapTwentyFive.cap_25.symm⟩,
    even_extremizer⟩

def publishedDegrees : List Nat :=
  [1,2,3,4,7,8,9,10,15,16,25,26,37,38,43,44,55,56,69,70,77,78,95,96,103,108]

theorem degree_table {M : Nat} (pos : 1≤M) (cap : M≤26) :
    extremalDegree M=publishedDegrees.getD (M-1) 0 := by
  interval_cases M
  · exact Projected.Census.row_1.2.2.2.2
  · exact Projected.Census.row_2.2.2.2.2
  · exact Projected.Census.row_3.2.2.2.2
  · exact Projected.Census.row_4.2.2.2.2
  · exact Projected.Census.row_5.2.2.2.2
  · exact Projected.Census.row_6.2.2.2.2
  · exact Projected.Census.row_7.2.2.2.2
  · exact Projected.Census.row_8.2.2.2.2
  · exact Projected.Census.row_9.2.2.2.2
  · exact Projected.Census.row_10.2.2.2.2
  · exact Projected.Census.row_11.2.2.2.2
  · exact Projected.Census.row_12.2.2.2.2
  · exact Projected.Census.row_13.2.2.2.2
  · exact Projected.Census.row_14.2.2.2.2
  · exact Projected.Census.row_15.2.2.2.2
  · exact Projected.Census.row_16.2.2.2.2
  · exact Projected.Census.row_17.2.2.2.2
  · exact Projected.Census.row_18.2.2.2.2
  · exact Projected.Census.row_19.2.2.2.2
  · exact Projected.Census.row_20.2.2.2.2
  · exact Projected.Census.row_21.2.2.2.2
  · exact Projected.Census.row_22.2.2.2.2
  · exact Projected.Census.row_23.2.2.2.2
  · exact Projected.Census.row_24.2.2.2.2
  · exact Projected.Census.row_25.2.2.2.2
  · exact Projected.Census.row_26.2.2.2.2

theorem exact_even_partition (M : Nat) :
    Projected.atMaximum 0 M =
      ((Projected.atMaximum 0 M).filter (fun S => 1∈S)) ∪ Projected.missingOne M ∧
    Disjoint ((Projected.atMaximum 0 M).filter (fun S => 1∈S)) (Projected.missingOne M) := by
  constructor
  · ext S
    rw [Finset.mem_union,Finset.mem_filter]
    constructor
    · intro h
      by_cases has : 1∈S
      · exact Or.inl ⟨h,has⟩
      · obtain ⟨even,top⟩ := Finset.mem_filter.mp h
        exact Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp even).1,top,has⟩)
    · rintro (⟨h,_⟩|h)
      · exact h
      · obtain ⟨mem,top,_⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,Projected.missing_even h⟩,top⟩
  · exact Finset.disjoint_left.mpr fun S a b =>
      (Finset.mem_filter.mp b).2.2 (Finset.mem_filter.mp a).2

end HiddenDegree.Enumeration
