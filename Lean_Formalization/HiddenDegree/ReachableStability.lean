import HiddenDegree.StabilityLoss
import HiddenDegree.RoutingUpper

namespace HiddenDegree.ReachableStability
open Walk TentEquality TentWeights StabilityLoss MidpointGraphs PolynomialFibers PolynomialBounds
open PolynomialConsequences Filter
noncomputable section

private theorem zero_iff {f : Nat → ℝ} (pos : ∀ n,0≤f n) :
    Tendsto f atTop (nhds 0) ↔ ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,f n<ε := by
  simp [Metric.tendsto_nhds,abs_of_nonneg (pos _)]

theorem loss_iff (A : Nat → List Nat) (r : Nat → Nat)
    (h : ∀ n,OddWalkRealizable (A n)) (cap : ∀ n s,s∈A n → s≤2*r n)
    (grow : Tendsto r atTop atTop) :
    Tendsto (fun n => (total (A n) (r n) : ℝ)/(r n : ℝ)^2) atTop (nhds 0) ↔
    Tendsto (fun n => ((missing (A n) (r n)).card : ℝ)/(r n : ℝ)) atTop (nhds 0) ∧
    ∀ η : ℝ, 0<η → Tendsto (fun n => ((interior (A n) (r n) η).card : ℝ)/(r n : ℝ)) atTop (nhds 0) := by
  let R (n : Nat) : ℝ := r n
  let L (n : Nat) : ℝ := total (A n) (r n)
  let B (n : Nat) : ℝ := (missing (A n) (r n)).card
  let I (η : ℝ) (n : Nat) : ℝ := (interior (A n) (r n) η).card
  have gr : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have positive := gr.eventually (eventually_gt_atTop (0:ℝ))
  have inverse : Tendsto (fun n => (R n)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp gr
  have bnd (n) : B n ≤ R n := by
    have s := Finset.card_le_card (Finset.filter_subset (·∉A n) (oddSums (r n)))
    have card : (oddSums (r n)).card=r n := by
      rw [oddSums,Finset.card_image_of_injective _ (by intro a b e; change 2*a+1=2*b+1 at e; omega),Finset.card_range]
    rw [card] at s
    dsimp [B,missing,R]
    exact_mod_cast s
  change Tendsto (fun n => L n/(R n)^2) _ _ ↔ Tendsto (fun n => B n/R n) _ _ ∧
    ∀ η : ℝ,0<η → Tendsto (fun n => I η n/R n) _ _
  constructor
  · intro loss
    constructor
    · apply (zero_iff (fun n => by dsimp [B,R]; positivity)).mpr
      intro ε he
      have small := (zero_iff (fun n => by dsimp [L,R]; positivity)).mp loss (ε^2/16) (by positivity)
      have inv := (zero_iff (fun n => by dsimp [R]; positivity)).mp inverse (ε^2/8) (by positivity)
      filter_upwards [positive,small,inv] with n rn lbound ibound
      have q : (B n)^2 ≤ 8*L n+4*B n := by dsimp [B,L]; exact_mod_cast missing_bound (A n) (r n)
      have ub := bnd n
      have one := (div_lt_iff₀ rn).mp (show 1/R n<ε^2/8 by simpa [one_div] using ibound)
      have two := (div_lt_iff₀ (sq_pos_of_pos rn)).mp lbound
      apply (div_lt_iff₀ rn).mpr
      by_contra! bad
      nlinarith [mul_le_mul bad bad (mul_nonneg he.le rn.le) (show 0≤B n by dsimp [B]; positivity),
        mul_lt_mul_of_pos_right one rn]
    · intro η hp
      apply (zero_iff (fun n => by dsimp [I,R]; positivity)).mpr
      intro ε he
      have small := (zero_iff (fun n => by dsimp [L,R]; positivity)).mp loss (2*η*ε) (by positivity)
      filter_upwards [positive,small] with n rn lbound
      have b := (interior_bounds (h n) (cap n) η hp).1
      change 2*η*R n*I η n≤L n at b
      have upper := (div_lt_iff₀ (sq_pos_of_pos rn)).mp lbound
      apply (div_lt_iff₀ rn).mpr
      by_contra! bad
      nlinarith [mul_le_mul_of_nonneg_left bad (show 0≤2*η*R n by positivity)]
  · rintro ⟨missingSmall,interiorSmall⟩
    apply (zero_iff (fun n => by dsimp [L,R]; positivity)).mpr
    intro ε he
    have mb := (zero_iff (fun n => by dsimp [B,R]; positivity)).mp missingSmall (ε/4) (by positivity)
    let η := ε/8
    have hp : 0<η := by dsimp [η]; positivity
    have ib := (zero_iff (fun n => by dsimp [I,R]; positivity)).mp (interiorSmall η hp) (ε/4) (by positivity)
    filter_upwards [positive,mb,ib] with n rn m i
    have upper := (interior_bounds (h n) (cap n) η hp).2
    change L n ≤ R n*(B n+I η n)+2*η*(R n)^2 at upper
    apply (div_lt_iff₀ (sq_pos_of_pos rn)).mpr
    have bm := mul_lt_mul_of_pos_right ((div_lt_iff₀ rn).mp m) rn
    have im := mul_lt_mul_of_pos_right ((div_lt_iff₀ rn).mp i) rn
    dsimp [η] at upper
    nlinarith [mul_pos he (sq_pos_of_pos rn)]

private theorem degree_interval {A : List Nat} (h : OddWalkRealizable A) :
    let d := minimumDegree (actualOddLabels A) (odd_spectrum_realizable h)
    independentWitnessCost A ≤ d ∧ d ≤ independentWitnessCost A+2*mst (reachableGraph A)+1 := by
  dsimp only
  rw [odd_minimum_degree h]
  obtain ⟨ks,adm,eq,supp⟩ := CollapseComparison.minimum_attained h
  have lo := compulsory_lower_bound supp
  obtain ⟨es,ce,labels,budget⟩ := Routing.covering_tour A h
  have feasible : 1+length 0 es∈CollapseComparison.walkCosts A := ⟨es,ce,rfl,labels⟩
  have up := Nat.sInf_le feasible
  change CollapseComparison.minimum A h ≤ _ at up
  omega

/-- Stability along arbitrary sequences of realizable odd spectra of exact
radius r tending to infinity. The interior count uses both endpoints of a
single representation, including endpoints on the boundary of the band. -/
theorem stability (A : Nat → List Nat) (r : Nat → Nat) (grow : Tendsto r atTop atTop)
    (real : ∀ n,OddWalkRealizable (A n)) (full : ∀ n,AllReachable (A n))
    (top : ∀ n,2*r n∈A n) (cap : ∀ n s,s∈A n → s≤2*r n) :
    Tendsto (fun n => (minimumDegree (actualOddLabels (A n)) (odd_spectrum_realizable (real n)) : ℝ)/
      (2*(r n : ℝ)+1)^2) atTop (nhds (1/8 : ℝ)) ↔
    Tendsto (fun n => ((missing (A n) (r n)).card : ℝ)/(r n : ℝ)) atTop (nhds 0) ∧
    ∀ η : ℝ,0<η → Tendsto (fun n => ((interior (A n) (r n) η).card : ℝ)/(r n : ℝ)) atTop (nhds 0) := by
  rw [← loss_iff A r real cap grow]
  let R (n : Nat) : ℝ := r n
  let D (n : Nat) : ℝ := minimumDegree (actualOddLabels (A n)) (odd_spectrum_realizable (real n))
  let L (n : Nat) : ℝ := total (A n) (r n)
  have gr : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have positive := gr.eventually (eventually_gt_atTop (0:ℝ))
  have inv : Tendsto (fun n => (R n)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp gr
  have sumLimit : Tendsto (fun n => D n/(R n)^2 + L n/(R n)^2) atTop (nhds (1/2 : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have small := grow.eventually (reachable_tree_uniform_subquadratic (ε/8) (by positivity))
    have tiny := gr.eventually (eventually_ge_atTop (4/ε))
    filter_upwards [positive,small,tiny,gr.eventually (eventually_ge_atTop (1:ℝ))] with n rn tr big one
    have tree := tr (A n) ((root_component_criterion _).mp (real n)).1 (cap n)
    obtain ⟨lo,hi⟩ := degree_interval (real n)
    have loss := loss_budget (real n) (full n) (cap n)
    change independentWitnessCost (A n) + total (A n) (r n)=_ at loss
    have lowNat : (r n)*(r n) ≤ 2*(minimumDegree _ (odd_spectrum_realizable (real n))+total (A n) (r n))+1 := by omega
    have highNat : 2*(minimumDegree _ (odd_spectrum_realizable (real n))+total (A n) (r n)) ≤
        (r n)*(r n)+4*mst (reachableGraph (A n))+3 := by omega
    have lower : (R n)^2 ≤ 2*(D n+L n)+1 := by dsimp [R,D,L]; rw [sq]; exact_mod_cast lowNat
    have upper : 2*(D n+L n) ≤ (R n)^2+4*(mst (reachableGraph (A n)) : ℝ)+3 := by
      dsimp [R,D,L]; rw [sq]; exact_mod_cast highNat
    change (mst (reachableGraph (A n)) : ℝ) ≤ ε/8*(R n)^2 at tree
    have scale := (div_le_iff₀ he).mp big
    have product := mul_le_mul_of_nonneg_right scale rn.le
    rw [Real.dist_eq,abs_lt,← add_div]
    constructor
    · have b : 1/2-ε < (D n+L n)/(R n)^2 := (lt_div_iff₀ (sq_pos_of_pos rn)).mpr (by nlinarith)
      linarith
    · have b : (D n+L n)/(R n)^2 < 1/2+ε := (div_lt_iff₀ (sq_pos_of_pos rn)).mpr (by nlinarith)
      linarith
  have factor : Tendsto (fun n => (2+(R n)⁻¹)^2) atTop (nhds (4:ℝ)) := by
    convert ((tendsto_const_nhds (x := (2:ℝ))).add inv).pow 2 using 1 <;> norm_num
  have transform : ∀ᶠ n in atTop,D n/(2*R n+1)^2 * (2+(R n)⁻¹)^2 = D n/(R n)^2 := by
    filter_upwards [positive] with n rn
    field_simp [rn.ne',show 2*R n+1≠0 by linarith]
  change Tendsto (fun n => D n/(2*R n+1)^2) _ _ ↔ Tendsto (fun n => L n/(R n)^2) _ _
  constructor
  · intro lim
    have d := (lim.mul factor).congr' transform
    have diff := sumLimit.sub d
    convert diff using 1 <;> simp <;> norm_num
  · intro lim
    have diff := sumLimit.sub lim
    have d : Tendsto (fun n => D n/(R n)^2) atTop (nhds (1/2:ℝ)) := by simpa using diff
    have out := d.div factor (by norm_num)
    convert out.congr' (transform.mono (fun n eq => by
      change D n/(R n)^2/(2+(R n)⁻¹)^2 = D n/(2*R n+1)^2
      have invNonneg : 0≤(R n)⁻¹ := by dsimp [R]; positivity
      have nz : 0<2+(R n)⁻¹ := by linarith
      apply (div_eq_iff (pow_ne_zero 2 nz.ne')).mpr
      exact eq.symm)) using 1 <;> norm_num

end
end HiddenDegree.ReachableStability
