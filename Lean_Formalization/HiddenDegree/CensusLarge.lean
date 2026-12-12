import HiddenDegree.CensusMedium
import HiddenDegree.CapTwentyFive
import HiddenDegree.CapTwentySix
import HiddenDegree.MissingOne26
import HiddenDegree.ParityFailure
import Batteries.Tactic.OpenPrivate

namespace HiddenDegree.Enumeration.Projected.Census
open PolynomialFibers

set_option Elab.async false
set_option exponentiation.threshold 67108864
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

theorem row_25 : CsvRow 25 103 0 0 0 103 := by
  apply csv_odd (by decide) (by decide) CapTwentyFive.cap_25
  · change extremalDegree 24<103
    rw [CapTwentyFour.cap_24]
    decide

theorem row_26 : CsvRow 26 0 108 108 2763502 108 := by
  apply csv_even (by decide) (by decide) CapTwentySix.cap_26
  · change extremalDegree 25<108
    rw [CapTwentyFive.cap_25]
    decide
  · obtain ⟨hit,r,eq⟩ := even_extremizer
    refine ⟨?_,by decide,?_⟩
    · intro S h real
      have cap := ((mem_cappedSpectra ..).mp (Finset.mem_filter.mp h).1).1
      exact (minimumDegree_le_extremalDegree real cap).trans_eq CapTwentySix.cap_26
    · intro _
      exact ⟨_,Finset.mem_filter.mpr ⟨hit,by decide⟩,r,eq.trans CapTwentySix.cap_26⟩
  · exact missing_one_26

end HiddenDegree.Enumeration.Projected.Census
