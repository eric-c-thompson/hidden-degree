import HiddenDegree.EvenShadow
import HiddenDegree.RoutingExtrema

/-! Positive entry defects at an inclusive cap on the augmented spectrum. -/
namespace HiddenDegree.PositiveDefect
open Walk MidpointGraphs EvenShadow PolynomialFibers PolynomialBounds PolynomialConsequences Routing
open Filter Asymptotics
noncomputable section

def defect {A : List Nat} {u : Nat} (h : OddWalkRealizable A) (reach : Reaches A 0 u) : ℤ :=
  (minimumDegree (augmentedSpectrum A u) (augment_accessible h reach).2 : ℤ) -
  (minimumDegree (actualOddLabels A) (odd_spectrum_realizable h) : ℤ) - 1

def values (M : Nat) : Set Nat := insert 0 {d | ∃ (A : List Nat) (h : OddWalkRealizable A)
  (u : Nat) (_ : 0<u) (reach : Reaches A 0 u), (∀ s∈augmentedSpectrum A u,s≤M) ∧
  d=(defect h reach).toNat}

def maximum (M : Nat) := sSup (values M)

theorem distance_upper {A : List Nat} {u : Nat} (h : OddWalkRealizable A) (reach : Reaches A 0 u) :
    defect h reach ≤ (u : ℤ)+originalDistance h reach := by
  have b := augmented_degree_upper h reach
  unfold defect
  omega

theorem radius_upper {A : List Nat} {u r : Nat} (h : OddWalkRealizable A) (reach : Reaches A 0 u)
    (cap : ∀ a∈A,a≤2*r) :
    (defect h reach).toNat ≤ u+(2*rothNumberNat (r+1)-1)*r := by
  have zero := ((root_component_criterion _).mp h).1
  have d : originalDistance h reach ≤ mst (reachableGraph A) := distance_le_tree (reachable_connected zero) _ _
  have tree := reachable_tree_bound A zero cap
  have up := distance_upper h reach
  omega

theorem pointwise {M d : Nat} (member : d∈values M) : d≤2*(M*rothNumberNat M) := by
  rcases member with rfl | ⟨A,h,u,pos,reach,cap,rfl⟩
  · omega
  have bounds (a) (ha : a∈A) : 2+a≤M := by
    apply cap
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨1+a,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),by omega⟩
  let r := M/2
  have c (a) (ha : a∈A) : a≤2*r := by have := bounds _ ha; dsimp [r]; omega
  have ucap := c _ reach.formal
  have b := radius_upper h reach c
  have roth : 1≤rothNumberNat (r+1) := by
    have low := rothNumberNat.monotone (show 1≤r+1 by omega)
    simpa using low
  have add : u+(2*rothNumberNat (r+1)-1)*r ≤ (2*rothNumberNat (r+1))*r := by
    have eq := congrArg (fun x : Nat => x*r) (show (2*rothNumberNat (r+1)-1)+1=2*rothNumberNat (r+1) by omega)
    simp only [Nat.add_mul,one_mul] at eq
    omega
  have mul := Nat.mul_le_mul (rothNumberNat.monotone (show r+1≤M by have := bounds _ reach.formal; dsimp [r]; omega))
    (show r≤M by dsimp [r]; omega)
  calc _ ≤ _ := b.trans add
       _ = 2*(rothNumberNat (r+1)*r) := by ring
       _ ≤ 2*(rothNumberNat M*M) := Nat.mul_le_mul_left 2 mul
       _ = _ := by ring

theorem attained (M : Nat) : maximum M ∈values M :=
  Nat.sSup_mem ⟨0,Or.inl rfl⟩ ⟨_,fun _ hm => pointwise hm⟩

theorem monotone : Monotone maximum := by
  intro M N mn
  apply le_csSup (s := values N) ⟨_,fun _ hm => pointwise hm⟩
  rcases attained M with z | ⟨A,h,u,pos,reach,cap,d⟩
  · exact Or.inl z
  · exact Or.inr ⟨A,h,u,pos,reach,fun s hs => (cap s hs).trans mn,d⟩

/-- The progression-free extremum and the positive defect use the same inclusive cap. -/
theorem upper (M : Nat) : maximum M ≤ 2*(M*rothNumberNat M) := pointwise (attained M)

theorem subquadratic : Tendsto (fun M : Nat => (maximum M : ℝ)/(M : ℝ)^2) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have roth := isLittleO_iff.mp rothNumberNat_isLittleO_id (show 0<ε/4 by positivity)
  simp only [RCLike.norm_natCast] at roth
  filter_upwards [eventually_ge_atTop 1,roth] with M hm h
  have mr : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have bound : (maximum M : ℝ)≤2*((M:ℝ)*rothNumberNat M) := by exact_mod_cast upper M
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ (sq_pos_of_pos mr)).mpr
  nlinarith [mul_le_mul_of_nonneg_left h mr.le,mul_pos pos (sq_pos_of_pos mr)]

/-- Transfer of any quantitative progression-free rate to the positive
defect and both routing extrema of Theorem 3.3. -/
theorem transfer (f : Nat → ℝ) (estimate : (fun M => (rothNumberNat M : ℝ)) =O[atTop]
      (fun M : Nat => (M:ℝ)*f M)) :
    (fun M => (maximum M : ℝ)) =O[atTop] (fun M : Nat => (M:ℝ)^2*f M) ∧
    (fun M => (maxRoutingError M : ℝ)) =O[atTop] (fun M : Nat => (M:ℝ)^2*f M) ∧
    (fun M => (maxTreeWeight M : ℝ)) =O[atTop] (fun M : Nat => (M:ℝ)^2*f M) := by
  obtain ⟨C,_,bound⟩ := estimate.exists_pos
  have use (v : Nat → Nat) (b : ∀ M,0<M → v M≤4*(M*rothNumberNat M)) :
      (fun M => (v M : ℝ)) =O[atTop] (fun M : Nat => (M:ℝ)^2*f M) := by
    apply isBigO_iff.mpr
    refine ⟨4*C,?_⟩
    filter_upwards [bound.bound,eventually_ge_atTop 1] with M hm pos
    have m : (0:ℝ)≤M := by positivity
    have rhs : (v M : ℝ)≤4*((M:ℝ)*rothNumberNat M) := by exact_mod_cast b M (by omega)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg m,abs_of_nonneg (Nat.cast_nonneg (v M) : (0:ℝ)≤v M),
      abs_of_nonneg (Nat.cast_nonneg (rothNumberNat M) : (0:ℝ)≤rothNumberNat M),
      abs_of_nonneg (sq_nonneg (M:ℝ))] at hm ⊢
    nlinarith [mul_le_mul_of_nonneg_left hm m]
  exact ⟨use _ (fun M _ => by have := upper M; omega),
    use _ (fun _ h => by obtain ⟨a,b⟩ := extrema_upper h; omega),
    use _ (fun _ h => by obtain ⟨a,b⟩ := extrema_upper h; omega)⟩

end
end HiddenDegree.PositiveDefect
