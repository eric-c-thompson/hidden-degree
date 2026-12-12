import HiddenDegree.EvenTarget62Walk
import HiddenDegree.WalkRealization

namespace HiddenDegree.EvenTarget62
open Walk WalkRealization PolynomialFibers

theorem attaining_walk : Represents counts.toFinset tour ∧ length 0 tour=61 := by
  have hz : 0∈counts.toFinset := by decide
  refine ⟨⟨by simpa only [hz, if_true] using tour_realizes.1, ?_⟩, tour_realizes.2.2⟩
  rw [if_pos hz]
  ext a
  simpa only [List.mem_toFinset] using tour_realizes.2.1 a

theorem degree : ∃ hr : Realizable counts.toFinset, minimumDegree _ hr = 62 := by
  let hr := (realizable_iff_represents _).mpr ⟨tour, attaining_walk.1⟩
  refine ⟨hr,?_⟩
  obtain ⟨p, deg, spec⟩ := representing_polynomial attaining_walk.1
  have up := minimumDegree_le hr p spec
  obtain ⟨xs, adm, full, eq⟩ := PolynomialSweep.minimumDegree_walk hr
  have hz : 0∈counts.toFinset := by decide
  simp only [hz, if_true, List.mem_toFinset] at adm full
  have lo := optimal_walk xs adm full
  rw [attaining_walk.2] at deg
  omega

end HiddenDegree.EvenTarget62
