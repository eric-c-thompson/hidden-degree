import HiddenDegree.DoubledCovering
import HiddenDegree.TreeWitnessBill
import HiddenDegree.OnePoleCoefficient
import HiddenDegree.EvenShadow

namespace HiddenDegree.ElementaryDegreeBounds
open Walk MidpointGraphs PolynomialFibers PolynomialBounds PolynomialConsequences EvenShadow
open DoubledTreeBill Filter
open private enter enter_adm enter_cost enter_support from HiddenDegree.EvenShadow
noncomputable section

theorem covering {A : List Nat} {r u : Nat} (hr : OddWalkRealizable A)
    (cap : ∀ a∈A,a≤2*r) (ru : Reaches A 0 u) :
    ∃ xs, endpoint u xs=0 ∧ (∀ a,a∈emissions 0 u xs ↔ a∈A) ∧
      u+Walk.length u xs≤travelBound r := by
  let root : vertices A := ⟨0,mem_vertices.mpr (.refl (by simpa using ((root_component_criterion A).mp hr).1))⟩
  obtain ⟨xs,done,full,cost⟩ := DoubledCovering.route hr cap ru
  have bound := TreeWitnessBill.combined hr cap root rfl
  change u+Walk.length u xs≤2*((∑ x∈Finset.univ.erase root,max x.val (r-x.val))+independentWitnessCost A) at cost
  refine ⟨xs,done,full,?_⟩
  unfold travelBound
  omega

theorem odd_degree {A : List Nat} {r : Nat} (hr : OddWalkRealizable A)
    (cap : ∀ a∈A,a≤2*r) :
    minimumDegree (actualOddLabels A) (odd_spectrum_realizable hr) ≤ 1+travelBound r := by
  obtain ⟨xs,done,full,bound⟩ := covering hr cap (u := 0)
    (.refl (by simpa using ((root_component_criterion A).mp hr).1))
  rw [odd_minimum_degree hr]
  have feasible : 1+Walk.length 0 xs∈CollapseComparison.walkCosts A := ⟨xs,done,rfl,full⟩
  change sInf (CollapseComparison.walkCosts A) ≤ _
  exact (Nat.sInf_le feasible).trans (by omega)

theorem even_degree {A : List Nat} {r u : Nat} (hr : OddWalkRealizable A)
    (cap : ∀ a∈A,a≤2*r) (ru : Reaches A 0 u) :
    minimumDegree (augmentedSpectrum A u) (augment_accessible hr ru).2 ≤ 2+travelBound r := by
  obtain ⟨xs,done,full,bound⟩ := covering hr cap ru
  have hz : 0∈augmentedSpectrum A u := Finset.mem_insert_self ..
  have rep : WalkRealization.Represents (augmentedSpectrum A u) (enter u xs) := by
    simp only [WalkRealization.Represents,hz,if_true]
    exact ⟨(enter_adm ..).mpr done,enter_support full⟩
  obtain ⟨p,deg,supp⟩ := WalkRealization.representing_polynomial rep
  have h := minimumDegree_le (augment_accessible hr ru).2 p supp
  rw [enter_cost] at deg
  omega

theorem all_caps (M : Nat) : extremalDegree M ≤ 2+travelBound (M/2) := by
  apply extremalDegree_le
  intro S h subset
  have cap (a) (ha : a∈S) : a≤M := Nat.le_of_lt_succ (Finset.mem_range.mp (subset ha))
  by_cases hz : 0∈S
  · obtain ⟨u,entry⟩ := exists_viable h hz
    obtain ⟨two,ru,same⟩ := viable_iff.mp entry
    have small (a) (ha : a∈internal S) : a≤2*(M/2) := by
      have := cap _ (mem_translated.mp (mem_internal.mp ha).1)
      omega
    have ub := even_degree (shadow_realizable two) small ru
    simpa only [← same] using ub
  · let A := normalizedOddLabels S
    obtain ⟨p,spec⟩ := h
    obtain ⟨xs,adm,full,_⟩ := odd_polynomial_walk p A (spec.trans (actual_normalized_odd hz).symm)
    have hr : OddWalkRealizable A := ⟨xs,adm,full⟩
    have small (a) (ha : a∈A) : a≤2*(M/2) := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      have := cap _ (Finset.mem_toList.mp hz)
      omega
    have ub := odd_degree hr small
    change minimumDegree (actualOddLabels (normalizedOddLabels S)) _ ≤ _ at ub
    simp only [actual_normalized_odd hz] at ub
    omega

theorem numerical_upper (M : Nat) : (extremalDegree M : ℝ) ≤
    (2/3 : ℝ)*(M:ℝ)^2 + 10*(M:ℝ)+63 := by
  let r := M/2
  have half : 2*r ≤ M := by dsimp [r]; omega
  have hr : 2*(r:ℝ) ≤ M := by exact_mod_cast half
  have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤2*(r:ℝ)) hr 2
  have cost : (extremalDegree M:ℝ) ≤ 2+(travelBound r:ℝ) := by exact_mod_cast all_caps M
  have bill := (abs_le.mp (travel_error r)).2
  nlinarith

def ratio (M : Nat) : ℝ := (extremalDegree M:ℝ)/(M:ℝ)^2

theorem eventual_upper (ε : ℝ) (positive : 0<ε) : ∀ᶠ M in atTop, ratio M < 2/3+ε := by
  have inv : Tendsto (fun M : Nat => (M:ℝ)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim := (inv.const_mul 10).add ((inv.pow 2).const_mul 63)
  have zero : 10*(0:ℝ)+63*0^2=0 := by norm_num
  rw [zero] at lim
  have small : ∀ᶠ M : Nat in atTop, 10*(M:ℝ)⁻¹ + 63*((M:ℝ)⁻¹)^2 < ε := lim (Iio_mem_nhds positive)
  filter_upwards [small,eventually_ge_atTop 1] with M near hM
  have pos : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  have bound := numerical_upper M
  have frac : ratio M ≤ 2/3+10*(M:ℝ)⁻¹+63*((M:ℝ)⁻¹)^2 := by
    unfold ratio
    apply (div_le_iff₀ (by positivity)).mpr
    convert bound using 1 <;> field_simp
  linarith

theorem coefficients : (1/16 : ℝ) ≤ liminf ratio atTop ∧ limsup ratio atTop ≤ 2/3 := by
  have below : atTop.IsBoundedUnder (·≥·) ratio := ⟨0,
    show ∀ᶠ n in atTop, 0≤ratio n from Eventually.of_forall (fun n => by unfold ratio; positivity)⟩
  have above : atTop.IsBoundedUnder (·≤·) ratio :=
    ⟨_,(eventual_upper 1 zero_lt_one).mono fun _ h => h.le⟩
  constructor
  · by_contra! bad
    let ε := (1/16-liminf ratio atTop)/2
    have pos : 0<ε := by dsimp [ε]; linarith
    have low := le_liminf_of_le (u := ratio) above.isCoboundedUnder_ge
      ((LeafColumns.one_pole_eventual_lower ε pos).mono fun _ h => h.le)
    dsimp [ε] at low
    linarith
  · by_contra! bad
    let ε := (limsup ratio atTop-2/3)/2
    have pos : 0<ε := by dsimp [ε]; linarith
    have up := limsup_le_of_le below.isCoboundedUnder_le ((eventual_upper ε pos).mono fun _ h => h.le)
    dsimp [ε] at up
    linarith

end
end HiddenDegree.ElementaryDegreeBounds
