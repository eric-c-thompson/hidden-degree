import HiddenDegree.ExtremalCoefficients

/-! Section 7. A positive excess over one eighth forces a quadratic
charge at inaccessible heights, even if extremizers have even degree. -/
namespace HiddenDegree.ExtremalCoefficients
open PolynomialFibers PolynomialBounds PolynomialConsequences Walk MidpointGraphs Routing Filter
open InaccessibleCharging TentWeights
open scoped Classical
noncomputable section

def hiddenTent (A : List Nat) (r : Nat) := ∑ m∈holes A,tent r (2*m)

/-- Radius is the actual maximum reachable height, so the tent is that
of this particular support and is not inflated to a larger cap. -/
theorem witness_with_holes {A : List Nat} (real : OddWalkRealizable A) :
    ∃ r, 2*r∈A ∧ (∀ a∈A,a≤2*r) ∧
      2*independentWitnessCost A≤r*r+1+hiddenTent A r := by
  obtain ⟨zero,reps⟩ := (root_component_criterion _).mp real
  have ne : (vertices A).Nonempty := ⟨0,mem_vertices.mpr (.refl zero)⟩
  let r := (vertices A).max' ne
  have top := (mem_vertices.mp ((vertices A).max'_mem ne)).formal
  have bound (a) (ha : a∈A) : a≤2*r := by
    obtain ⟨x,y,hx,hy,sum⟩ := reps _ ha
    have bx : x≤r := (vertices A).le_max' _ (mem_vertices.mpr hx)
    have by' : y≤r := (vertices A).le_max' _ (mem_vertices.mpr hy)
    omega
  refine ⟨r,top,bound,?_⟩
  obtain ⟨_,_,yes,no⟩ := GlobalWitness.tent_budgets real top bound
  dsimp only [hiddenTent,r]
  by_cases h : ∃ s∈A,s%2=1
  · have := yes h; omega
  · have := no h; omega

def QuadraticHoles (δ : ℝ) (M : Nat) : Prop :=
  ∃ (S : Finset Nat), Realizable S ∧ 0∉S ∧ (∀ n∈S,n≤M) ∧
    ∃ r, 2*r∈normalizedOddLabels S ∧ (∀ a∈normalizedOddLabels S,a≤2*r) ∧
      δ*(M:ℝ)^2≤(hiddenTent (normalizedOddLabels S) r : ℝ)

theorem excess_forces_charge (δ : ℝ) (positive : 0<δ) :
    ∀ᶠ M : Nat in atTop, 1/8+δ<ratio M → QuadraticHoles δ M := by
  obtain ⟨K,hK⟩ := exists_nat_ge (8/δ)
  filter_upwards [eventually_ge_atTop (max K 1),EvenShadow.odd_comparison_uniform (δ/8) (by positivity),
    uniform_routing_error (δ/8) (by positivity)] with M large transfer small
  intro excess
  have m : 1≤M := (le_max_right K 1).trans large
  obtain ⟨E,hm,hE,attain⟩ := extremalDegree_attained (by omega : 0<M)
  obtain ⟨S,hs,odd,cap,compare⟩ := transfer E hE (fun n hn => by
    have := Finset.mem_range.mp (((mem_cappedSpectra M E).mp hm).1 hn)
    omega)
  let A := normalizedOddLabels S
  have real : OddWalkRealizable A := by
    obtain ⟨p,spec⟩ := hs
    obtain ⟨ks,adm,supp,_⟩ := odd_polynomial_walk p A (spec.trans (actual_normalized_odd odd).symm)
    exact ⟨ks,adm,supp⟩
  obtain ⟨r,top,bound,charge⟩ := witness_with_holes real
  refine ⟨S,hs,odd,cap,r,top,bound,?_⟩
  have rad : 2*r≤M := by
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp top
    have := cap _ (Finset.mem_toList.mp hn)
    change n-1=2*r at eq
    omega
  have rr : (2*(r:ℝ))^2≤(M:ℝ)^2 := by
    have le : 2*(r:ℝ)≤M := by exact_mod_cast rad
    gcongr
  have bill : 2*(independentWitnessCost A : ℝ)≤(r:ℝ)*r+1+(hiddenTent A r:ℝ) := by
    exact_mod_cast charge
  have err := (small S hs odd (fun a ha => by have := cap a ha; omega)).2
  have d : (minimumDegree S hs : ℝ)≤
      ((minimumDegree S hs-1-independentWitnessCost A : Nat) : ℝ)+1+(independentWitnessCost A:ℝ) := by
    exact_mod_cast (by omega : minimumDegree S hs≤
      (minimumDegree S hs-1-independentWitnessCost A)+1+independentWitnessCost A)
  have br : (K:ℝ)≤M := by exact_mod_cast ((le_max_left K 1).trans large)
  have size := (div_le_iff₀ positive).mp (hK.trans br)
  have mr : (1:ℝ)≤M := by exact_mod_cast m
  rw [ratio,attain] at excess
  have hi := (lt_div_iff₀ (show (0:ℝ)<(M:ℝ)^2 by positivity)).mp excess
  change δ*(M:ℝ)^2≤(hiddenTent A r:ℝ)
  change ((minimumDegree S hs-1-independentWitnessCost A : Nat) : ℝ)≤δ/8*(M:ℝ)^2 at err
  nlinarith [mul_le_mul_of_nonneg_right size (Nat.cast_nonneg M)]

theorem positive_quadratic_tent (h : 1/8<limsup ratio atTop) :
    ∃ δ : ℝ, 0<δ ∧ ∃ᶠ M : Nat in atTop, QuadraticHoles δ M := by
  let δ := (limsup ratio atTop-1/8)/2
  have pos : 0<δ := by dsimp [δ]; linarith
  have below : atTop.IsBoundedUnder (·≥·) ratio :=
    ⟨0,show ∀ᶠ n in atTop, 0≤ratio n from Eventually.of_forall (fun n => by unfold ratio; positivity)⟩
  have freq := frequently_lt_of_lt_limsup below.isCoboundedUnder_le
    (by dsimp [δ]; linarith : 1/8+δ<limsup ratio atTop)
  exact ⟨δ,pos,(freq.and_eventually (excess_forces_charge δ pos)).mono (fun _ e => e.2 e.1)⟩

end
end HiddenDegree.ExtremalCoefficients
