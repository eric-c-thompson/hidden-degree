import HiddenDegree.GlobalWitness
import HiddenDegree.ReachableCoefficient
import HiddenDegree.EvenShadow

namespace HiddenDegree.ExtremalCoefficients
open PolynomialFibers PolynomialBounds PolynomialConsequences Walk MidpointGraphs Routing Filter
open scoped Classical
noncomputable section

private theorem odd_bound {M : Nat} {S : Finset Nat} (hs : Realizable S) (odd : 0∉S)
    (cap : ∀ n∈S,n≤M) :
    (minimumDegree S hs : ℝ) ≤ ((Real.sqrt 7-2)/4)*(M : ℝ)^2+2+
      2*(mst (reachableGraph (normalizedOddLabels S)) : ℝ) := by
  let A := normalizedOddLabels S
  have hr : OddWalkRealizable A := by
    obtain ⟨p,hp⟩ := hs
    obtain ⟨ks,adm,supp,_⟩ := odd_polynomial_walk p A (hp.trans (actual_normalized_odd odd).symm)
    exact ⟨ks,adm,supp⟩
  obtain ⟨zero,reps⟩ := (root_component_criterion _).mp hr
  have nonempty : (vertices A).Nonempty := ⟨0,mem_vertices.mpr (.refl zero)⟩
  let r := (vertices A).max' nonempty
  have top := (mem_vertices.mp ((vertices A).max'_mem nonempty)).formal
  have bounded (a) (ha : a∈A) : a≤2*r := by
    obtain ⟨x,y,hx,hy,sum⟩ := reps _ ha
    have bx : x≤r := (vertices A).le_max' _ (mem_vertices.mpr hx)
    have by' : y≤r := (vertices A).le_max' _ (mem_vertices.mpr hy)
    omega
  have bs := GlobalWitness.coefficient_bound hr top bounded
  have reached : 2*r≤M := by
    obtain ⟨s,hm,eq⟩ := List.mem_map.mp top
    have b := cap _ (Finset.mem_toList.mp hm)
    change s-1=2*r at eq
    omega
  have rad : (2*(r:ℝ))^2 ≤ (M:ℝ)^2 := by
    have le : 2*(r:ℝ)≤M := by exact_mod_cast reached
    gcongr
  have coeff : 0≤Real.sqrt 7-2 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤7 by norm_num),Real.sqrt_nonneg 7]
  have finite := (compulsory_degree_bounds hs odd).2
  have degree : minimumDegree S hs ≤ independentWitnessCost A+2*mst (reachableGraph A)+1 := by
    change _ ≤ independentWitnessCost A+2*mst (reachableGraph A) at finite
    omega
  have d : (minimumDegree S hs : ℝ) ≤ (independentWitnessCost A : ℝ)+2*(mst (reachableGraph A) : ℝ)+1 := by
    exact_mod_cast degree
  change _ ≤ _+2+2*(mst (reachableGraph A) : ℝ)
  nlinarith [mul_le_mul_of_nonneg_left rad coeff]

def ratio (M : Nat) : ℝ := (extremalDegree M : ℝ)/(M : ℝ)^2
def upperCoefficient : ℝ := (Real.sqrt 7-2)/4

theorem upper_eventually (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ M : Nat in atTop, ratio M ≤ upperCoefficient+ε := by
  obtain ⟨K,hK⟩ := exists_nat_ge (8/ε)
  filter_upwards [eventually_ge_atTop (max K 1),EvenShadow.odd_comparison_uniform (ε/4) (by positivity),
    reachable_tree_uniform_subquadratic (ε/8) (by positivity)] with M large transfer small
  have m : 1≤M := (le_max_right K 1).trans large
  obtain ⟨E,hm,hE,attain⟩ := extremalDegree_attained (by omega : 0<M)
  obtain ⟨S,hs,odd,cap,compare⟩ := transfer E hE (fun n hn => by
    have := Finset.mem_range.mp (((mem_cappedSpectra M E).mp hm).1 hn)
    omega)
  let A := normalizedOddLabels S
  have realA : OddWalkRealizable A := by
    obtain ⟨p,spec⟩ := hs
    obtain ⟨ks,adm,supp,_⟩ := odd_polynomial_walk p A (spec.trans (actual_normalized_odd odd).symm)
    exact ⟨ks,adm,supp⟩
  have tree := small A ((root_component_criterion _).mp realA).1 (by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
    have := cap _ (Finset.mem_toList.mp hn)
    omega)
  have bound := odd_bound hs odd cap
  have br : (K:ℝ)≤M := by exact_mod_cast ((le_max_left K 1).trans large)
  have size := (div_le_iff₀ pos).mp (hK.trans br)
  have mr : (1:ℝ)≤M := by exact_mod_cast m
  change (mst (reachableGraph (normalizedOddLabels S)) : ℝ) ≤ _ at tree
  rw [ratio,attain,upperCoefficient]
  apply (div_le_iff₀ (show (0:ℝ)<(M:ℝ)^2 by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right size (Nat.cast_nonneg M)]

/-- Both global inequalities and the sharp restricted limit of Theorem 1.1,
with extrema over the inclusive cap on actual real fiber cardinalities. -/
theorem main :
    ((1:ℝ)/8 ≤ liminf ratio atTop) ∧
    liminf ratio atTop ≤ limsup ratio atTop ∧
    limsup ratio atTop ≤ (Real.sqrt 7-2)/4 ∧
    Tendsto (fun M : Nat => (ReachableCoefficient.restrictedDegree M : ℝ)/(M : ℝ)^2) atTop (nhds (1/8 : ℝ)) := by
  have below : atTop.IsBoundedUnder (·≥·) ratio :=
    ⟨0,show ∀ᶠ n in atTop, 0≤ratio n from Eventually.of_forall (fun n => by unfold ratio; positivity)⟩
  have above : atTop.IsBoundedUnder (·≤·) ratio := ⟨_,upper_eventually 1 zero_lt_one⟩
  refine ⟨?_,liminf_le_limsup above below,?_,ReachableCoefficient.restricted_limit⟩
  · by_contra! bad
    let ε := (1/8-liminf ratio atTop)/2
    have pos : 0<ε := by dsimp [ε]; linarith
    have b := le_liminf_of_le (u := ratio) above.isCoboundedUnder_ge
      ((ReachableCoefficient.global_eventual_lower ε pos).mono (fun _ h => h.le))
    dsimp [ε] at b
    linarith
  · change limsup ratio atTop ≤ upperCoefficient
    by_contra! bad
    let ε := (limsup ratio atTop-upperCoefficient)/2
    have pos : 0<ε := by dsimp [ε]; linarith
    have b := limsup_le_of_le below.isCoboundedUnder_le (upper_eventually ε pos)
    dsimp [ε] at b
    linarith

end
end HiddenDegree.ExtremalCoefficients
