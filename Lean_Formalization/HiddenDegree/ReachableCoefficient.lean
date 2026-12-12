import HiddenDegree.RoutingExtrema
import HiddenDegree.TwoPoleDegree
import HiddenDegree.TentWeights

/-! The sharp leading coefficient when all formal heights are reachable. -/
namespace HiddenDegree.ReachableCoefficient
open Walk MidpointGraphs Routing TentWeights PolynomialFibers PolynomialBounds PolynomialConsequences
open FigureTwo Filter Asymptotics
open scoped Classical
noncomputable section

def candidates (M : Nat) := (oddCandidates M).filter (fun U => AllReachable U.toList)

def value (U : Finset Nat) : Nat :=
  if h : OddWalkRealizable U.toList then minimumDegree _ (odd_spectrum_realizable h) else 0

def restrictedDegree (M : Nat) := (candidates M).sup value

theorem restricted_le_global (M : Nat) : restrictedDegree M ≤ extremalDegree M := by
  apply Finset.sup_le
  intro U hu
  have c := (Finset.mem_filter.mp hu).1
  have hr := (Finset.mem_filter.mp c).2
  rw [value,dif_pos hr]
  apply minimumDegree_le_extremalDegree
  intro n hn
  have cap := ((candidates_exact M _).mp ⟨U,c,rfl⟩).2.2 n hn
  exact Finset.mem_range.mpr (by omega)

theorem restricted_upper {M : Nat} (positive : 0<M) :
    8*restrictedDegree M ≤ M*M+12+32*(M*rothNumberNat M) := by
  classical
  by_cases empty : (candidates M).Nonempty
  · obtain ⟨U,hu,best⟩ := (candidates M).exists_mem_eq_sup empty value
    obtain ⟨c,full⟩ := Finset.mem_filter.mp hu
    obtain ⟨sub,h⟩ := Finset.mem_filter.mp c
    let r := (M-1)/2
    have cap (a) (ha : a∈U.toList) : a ≤ 2*r + (M-1)%2 := by
      have b := Finset.mem_range.mp (Finset.mem_powerset.mp sub (Finset.mem_toList.mp ha))
      dsimp [r]
      omega
    have heights (x) (hx : Reaches U.toList 0 x) : x≤r := by
      have b := cap _ hx.formal
      omega
    have realCap (a) (ha : a∈U.toList) : a≤2*r := by
      obtain ⟨x,y,hx,hy,eq⟩ := ((root_component_criterion _).mp h).2 a ha
      have := heights x hx
      have := heights y hy
      omega
    obtain ⟨ks,adm,supp,budget⟩ := covering_tour U.toList h
    have feasible : 1+length 0 ks ∈ CollapseComparison.walkCosts U.toList := ⟨ks,adm,rfl,supp⟩
    have upper := Nat.sInf_le feasible
    have wb := reachable_bill_upper h realCap full
    have tree := (Finset.le_sup (f := fun U : Finset Nat => mst (reachableGraph U.toList)) c).trans (extrema_upper positive).2
    have rr : 2*r≤M := by dsimp [r]; omega
    have square := Nat.mul_le_mul rr rr
    have sq : 4*(r*r)≤M*M := by
      calc 4*(r*r) = (2*r)*(2*r) := by ring
           _ ≤ M*M := square
    change 8*((candidates M).sup value) ≤ _
    rw [best,value,dif_pos h,odd_minimum_degree h]
    change CollapseComparison.minimum U.toList h ≤ 1+length 0 ks at upper
    omega
  · simp [restrictedDegree,Finset.not_nonempty_iff_eq_empty.mp empty]

theorem two_pole_lower {M : Nat} (large : 5≤M) :
    let q := (M-1)/4
    1+2*q*q ≤ restrictedDegree M := by
  let q := (M-1)/4
  have pos : 0<q := by dsimp [q]; omega
  let A := twoPoleLabels q
  let U := A.toFinset
  have mem (a) : a∈U.toList ↔ a∈A := by simp [U]
  have ha := TwoPoleDegree.realizable pos
  obtain ⟨ks,adm,supp⟩ := ha
  have h : OddWalkRealizable U.toList := ⟨ks,adm,fun a => (supp a).trans (mem a).symm⟩
  have c : U∈candidates M := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,h⟩,?_⟩
    · intro a hm
      have := (CollapseFamily.mem_twoPoleLabels ..).mp (List.mem_toFinset.mp hm)
      apply Finset.mem_range.mpr
      dsimp [q] at this
      omega
    · intro x hx
      exact (TwoPoleDegree.all_reachable pos x ((mem _).mp hx)).mono (fun a h => (mem a).mpr h)
  have eq : actualOddLabels U.toList=actualOddLabels A := by
    ext n
    simp only [actualOddLabels,List.mem_toFinset,List.mem_map,mem]
  have realA := TwoPoleDegree.realizable pos
  have transport {S T : Finset Nat} (e : S=T) (hs : Realizable S) (ht : Realizable T) :
      minimumDegree S hs = minimumDegree T ht := by subst T; rfl
  have degreeEq := transport eq (odd_spectrum_realizable h) (odd_spectrum_realizable realA)
  have ub := Finset.le_sup (f := value) c
  rw [value,dif_pos h,degreeEq,TwoPoleDegree.exact_degree pos] at ub
  change 1+2*q*q ≤ (candidates M).sup value
  omega

private theorem lower_comparison {M : Nat} (h : 5≤M) :
    M*M ≤ 8*restrictedDegree M + 8*M+16 := by
  let q := (M-1)/4
  have lo := two_pole_lower h
  change 1+2*q*q ≤ _ at lo
  have floor : M≤4*q+4 := by dsimp [q]; omega
  have floor' : 4*q≤M := by dsimp [q]; omega
  have sq := Nat.mul_le_mul floor floor
  nlinarith

/-- The limit uses all positive cap values, including caps between
consecutive members of the extremizing two-pole family. -/
theorem restricted_limit : Tendsto (fun M : Nat => (restrictedDegree M : ℝ)/(M : ℝ)^2)
    atTop (nhds (1/8 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_ge (64/ε)
  have roth := isLittleO_iff.mp rothNumberNat_isLittleO_id (show 0<ε/16 by positivity)
  simp only [RCLike.norm_natCast] at roth
  filter_upwards [eventually_ge_atTop (max K 5),roth] with M hm hr
  have pos : 5≤M := (le_max_right K 5).trans hm
  have ko : (K : ℝ) ≤ M := by exact_mod_cast (le_trans (le_max_left K 5) hm)
  have size := (div_le_iff₀ he).mp (hK.trans ko)
  have mpos : (0 : ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have m5 : (5 : ℝ)≤M := by exact_mod_cast pos
  have ul : 8*(restrictedDegree M : ℝ) ≤ (M : ℝ)*M+12+32*((M : ℝ)*rothNumberNat M) := by
    exact_mod_cast restricted_upper (by omega : 0<M)
  have ll : (M : ℝ)*M ≤ 8*(restrictedDegree M : ℝ) + 8*M+16 := by exact_mod_cast lower_comparison pos
  have lower := mul_le_mul_of_nonneg_right size mpos.le
  have upper := mul_le_mul_of_nonneg_left hr mpos.le
  rw [Real.dist_eq,abs_lt]
  constructor
  · have b : (1/8 : ℝ)-ε < (restrictedDegree M : ℝ)/(M : ℝ)^2 :=
      (lt_div_iff₀ (sq_pos_of_pos mpos)).mpr (by nlinarith)
    linarith
  · have b : (restrictedDegree M : ℝ)/(M : ℝ)^2 < 1/8+ε :=
      (div_lt_iff₀ (sq_pos_of_pos mpos)).mpr (by nlinarith)
    linarith

theorem global_eventual_lower (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ M : Nat in atTop, (1/8 : ℝ)-ε < (extremalDegree M : ℝ)/(M : ℝ)^2 := by
  have ev := Metric.tendsto_nhds.mp restricted_limit ε pos
  filter_upwards [ev] with M hm
  rw [Real.dist_eq,abs_lt] at hm
  have le : (restrictedDegree M : ℝ)/(M : ℝ)^2 ≤ (extremalDegree M : ℝ)/(M : ℝ)^2 := by
    gcongr
    exact_mod_cast restricted_le_global M
  exact (by linarith [hm.1] : (1/8 : ℝ)-ε < (restrictedDegree M : ℝ)/(M : ℝ)^2).trans_le le

end
end HiddenDegree.ReachableCoefficient
