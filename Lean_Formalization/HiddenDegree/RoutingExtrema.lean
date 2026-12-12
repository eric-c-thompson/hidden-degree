import HiddenDegree.ProgressionFreeStars

/-! Maxima over the odd spectra of inclusive cap M and their sharp order. -/
namespace HiddenDegree.Routing
open MidpointGraphs Walk PolynomialBounds PolynomialFibers PolynomialConsequences ProgressionFreeStars
open Filter Asymptotics
open scoped Classical
noncomputable section

def oddCandidates (M : Nat) : Finset (Finset Nat) :=
  (Finset.range M).powerset.filter (fun U => OddWalkRealizable U.toList)

def errorAt (U : Finset Nat) : Nat :=
  if h : OddWalkRealizable U.toList then
    minimumDegree (actualOddLabels U.toList) (odd_spectrum_realizable h) - 1 - independentWitnessCost U.toList
  else 0

def maxRoutingError (M : Nat) := (oddCandidates M).sup errorAt
def maxTreeWeight (M : Nat) := (oddCandidates M).sup (fun U => mst (reachableGraph U.toList))

/-- Normalization parametrizes precisely the actual odd spectra at the cap. -/
theorem candidates_exact (M : Nat) (S : Finset Nat) :
    (∃ U∈oddCandidates M, actualOddLabels U.toList = S) ↔
      Realizable S ∧ 0 ∉ S ∧ ∀ n∈S, n≤M := by
  constructor
  · rintro ⟨U,hu,rfl⟩
    obtain ⟨sub,h⟩ := Finset.mem_filter.mp hu
    refine ⟨odd_spectrum_realizable h,by simp [actualOddLabels],?_⟩
    intro n hn
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    have b := Finset.mem_range.mp (Finset.mem_powerset.mp sub (Finset.mem_toList.mp hk))
    omega
  · rintro ⟨hr,z,cap⟩
    let U := (normalizedOddLabels S).toFinset
    have eq : actualOddLabels U.toList = S := by
      rw [← actual_normalized_odd z]
      ext n
      simp [actualOddLabels,U]
    obtain ⟨p,hs⟩ := hr
    obtain ⟨ks,adm,supp,_⟩ := odd_polynomial_walk p U.toList (hs.trans eq.symm)
    refine ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,ks,adm,supp⟩,eq⟩
    intro a ha
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have := cap n (Finset.mem_toList.mp hn)
    have : n≠0 := fun e => z (e ▸ Finset.mem_toList.mp hn)
    exact Finset.mem_range.mpr (by omega)

theorem candidates_injective : Function.Injective (fun U : Finset Nat => actualOddLabels U.toList) := by
  intro U V eq
  ext n
  have := Finset.ext_iff.mp eq (1+n)
  simpa [actualOddLabels] using this

private theorem error_le_twice_tree (U : Finset Nat) (hr : OddWalkRealizable U.toList) :
    errorAt U ≤ 2 * mst (reachableGraph U.toList) := by
  obtain ⟨ks,ha,hs,hb⟩ := covering_tour U.toList hr
  have feasible : 1+length 0 ks ∈ CollapseComparison.walkCosts U.toList := ⟨ks,ha,rfl,hs⟩
  have le := Nat.sInf_le feasible
  rw [errorAt,dif_pos hr,odd_minimum_degree hr]
  change CollapseComparison.minimum U.toList hr ≤ 1+length 0 ks at le
  omega

theorem extrema_upper {M : Nat} (positive : 0<M) :
    maxRoutingError M ≤ 2*maxTreeWeight M ∧ maxTreeWeight M ≤ 2*(M*rothNumberNat M) := by
  constructor
  · apply Finset.sup_le
    intro U hu
    have le := Finset.le_sup (f := fun U : Finset Nat => mst (reachableGraph U.toList)) hu
    exact (error_le_twice_tree U (Finset.mem_filter.mp hu).2).trans (Nat.mul_le_mul_left 2 le)
  · apply Finset.sup_le
    intro U hu
    obtain ⟨sub,real⟩ := Finset.mem_filter.mp hu
    have bound (a) (ha : a∈U.toList) : a ≤ 2*(M/2) := by
      have h := Finset.mem_range.mp (Finset.mem_powerset.mp sub (Finset.mem_toList.mp ha))
      omega
    have tree := reachable_tree_bound _ ((root_component_criterion _).mp real).1 bound
    have roth := rothNumberNat.monotone (show M/2+1 ≤ M by omega)
    calc _ ≤ (2*rothNumberNat (M/2+1)-1)*(M/2) := tree
         _ ≤ (2*rothNumberNat M)*M := Nat.mul_le_mul (by omega) (by omega)
         _ = _ := by ring

/-- Partition an interval of m sites into at most k intervals of length n. -/
theorem roth_interval_cover (m k n : Nat) (hm : m ≤ k*n) : rothNumberNat m ≤ k*rothNumberNat n := by
  apply (rothNumberNat.monotone hm).trans
  clear hm
  induction k with
  | zero => simp [rothNumberNat_zero]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)

theorem roth_number_consecutive (a n : Nat) :
    addRothNumber (Finset.Ico a (a+n)) = rothNumberNat n := by simp [addRothNumber_Ico]

theorem roth_interval_subdivision (m n : Nat) (positive : 0<n) :
    rothNumberNat m ≤ (m/n + (if m%n=0 then 0 else 1))*rothNumberNat n := by
  apply roth_interval_cover
  have decomp := Nat.mod_add_div m n
  rw [Nat.mul_comm n (m/n)] at decomp
  have := Nat.mod_lt m positive
  split_ifs <;> simp only [Nat.add_zero,Nat.add_mul,Nat.one_mul] <;> omega

theorem star_cap {N : Nat} (hn : 0<N) (X : Finset Nat) (sub : X ⊆ Finset.range N) :
    ∀ n ∈ actualOddLabels (labels (X.image (fun x => 2*N+1+2*x))), n ≤ 8*N-1 := by
  intro n h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  rcases mem_labels.mp ha with rfl | hm | ⟨b,hb,rfl⟩
  · omega
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    have := Finset.mem_range.mp (sub hx)
    omega
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    have := Finset.mem_range.mp (sub hx)
    omega

theorem progression_free_stars_lower {M : Nat} (large : 17 ≤ M) :
    let N := (M-1)/8
    2*N*rothNumberNat N ≤ maxRoutingError M ∧ 2*N*rothNumberNat N ≤ maxTreeWeight M := by
  let N := (M-1)/8
  obtain ⟨X,capX,sizeX,freeX⟩ := rothNumberNat_spec N
  let f := fun x : Nat => 2*N+1+2*x
  let H := X.image f
  have odd (h) (hh : h ∈ H) : h%2=1 := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hh
    dsimp [f]
    omega
  have free : ThreeAPFree (H : Set Nat) := by
    apply threeAPFree_iff_eq_right.mpr
    intro a ha b hb c hc eq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    dsimp [f] at eq
    exact congrArg f (threeAPFree_iff_eq_right.mp freeX hx hy hz (by omega))
  let U := insert 0 (H ∪ H.image (2*·))
  have capH (h) (hh : h∈H) : 2*N ≤ h ∧ h ≤ 4*N-1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
    have := Finset.mem_range.mp (capX hx)
    dsimp [f]
    omega
  have cand : U ∈ oddCandidates M := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,realizable H⟩
    intro a ha
    have actual : a∈labels H := Finset.mem_toList.mpr ha
    apply Finset.mem_range.mpr
    rcases mem_labels.mp actual with rfl | h | ⟨x,hx,rfl⟩
    · omega
    · have := capH _ h
      dsimp [N] at this
      omega
    · have := capH _ hx
      dsimp [N] at this
      omega
  have err : errorAt U = ∑ h∈H,h := by
    rw [errorAt,dif_pos (show OddWalkRealizable U.toList from realizable H)]
    change minimumDegree (actualOddLabels (labels H)) _ - 1 - independentWitnessCost (labels H) = _
    rw [star_minimum odd free,star_witness_sum odd]
    omega
  have bill : 2*N*rothNumberNat N ≤ ∑ h∈H,h := by
    have size : H.card = rothNumberNat N := by
      rw [Finset.card_image_of_injective X (show Function.Injective f by intro a b h; dsimp [f] at h; omega),sizeX]
    calc _ = ∑ _h∈H,2*N := by simp [size,Nat.mul_comm]
         _ ≤ _ := Finset.sum_le_sum (fun h hh => (capH h hh).1)
  exact ⟨Finset.le_sup_of_le (f := errorAt) cand (err ▸ bill),
    Finset.le_sup_of_le (f := fun U : Finset Nat => mst (reachableGraph U.toList)) cand
      (bill.trans_eq (star_tree_weight odd free).symm)⟩

theorem extrema_lower {M : Nat} (large : 17 ≤ M) :
    M*rothNumberNat M ≤ 128*maxRoutingError M ∧ M*rothNumberNat M ≤ 128*maxTreeWeight M := by
  let N := (M-1)/8
  have cap : M ≤ 16*N := by dsimp [N]; omega
  have roth := roth_interval_cover M 16 N cap
  have prod := Nat.mul_le_mul cap roth
  have bounds := progression_free_stars_lower large
  change 2*N*rothNumberNat N ≤ _ ∧ 2*N*rothNumberNat N ≤ _ at bounds
  have scaled : M*rothNumberNat M ≤ 128*(2*N*rothNumberNat N) := by
    calc _ ≤ (16*N)*(16*rothNumberNat N) := prod
         _ = _ := by ring
  exact ⟨scaled.trans (Nat.mul_le_mul_left _ bounds.1),scaled.trans (Nat.mul_le_mul_left _ bounds.2)⟩

/-- Sharp-order equivalence of the two uniform extrema, with the manuscript's
inclusive cap and actual polynomial minimum degree. -/
theorem sharp_order :
    (fun M => (maxRoutingError M : ℝ)) =Θ[atTop] (fun M => (maxTreeWeight M : ℝ)) ∧
    (fun M => (maxTreeWeight M : ℝ)) =Θ[atTop] (fun M => ((M*rothNumberNat M : Nat) : ℝ)) := by
  have bound {f g : Nat → Nat} (k : Nat) (h : ∀ M, 17 ≤ M → f M ≤ k*g M) :
      (fun M => (f M : ℝ)) =O[atTop] (fun M => (g M : ℝ)) := by
    apply isBigO_iff.mpr
    refine ⟨k,eventually_atTop.mpr ⟨17,fun M hm => ?_⟩⟩
    simp only [RCLike.norm_natCast]
    exact_mod_cast h M hm
  have t := bound 2 (fun M (hm : 17 ≤ M) => (extrema_upper (by omega : 0<M)).2)
  have e := bound 128 (fun _ hm => (extrema_lower hm).1)
  exact ⟨⟨bound 2 (fun M hm => (extrema_upper (by omega : 0<M)).1), t.trans e⟩,
    ⟨t,bound 128 (fun _ hm => (extrema_lower hm).2)⟩⟩

end
end HiddenDegree.Routing
