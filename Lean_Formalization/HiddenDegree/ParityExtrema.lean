import HiddenDegree.EvenShadow
import HiddenDegree.RoutingExtrema

/-! Parity lift, the exact decomposition at an even cap, and successive-cap error. -/
namespace HiddenDegree.ParityExtrema
open Walk PolynomialFibers PolynomialBounds PolynomialConsequences Routing Filter Asymptotics
open scoped Classical
noncomputable section

def lift (S : Finset Nat) := insert 0 (insert 1 (S.image Nat.succ))

private theorem lift_eq (S : List Nat) : (liftLabels S).toFinset=lift S.toFinset := by
  ext n; simp [lift,liftLabels]

theorem degree_lift {S : Finset Nat} (hs : Realizable S) (odd : 0∉S) :
    ∃ he : Realizable (lift S),minimumDegree _ he=minimumDegree S hs+1 := by
  have real : Realizable S.toList.toFinset := by simpa using hs
  obtain ⟨h,eq⟩ := polynomial_parity_lift S.toList real (by
    intro n hn
    have h := Finset.mem_toList.mp hn
    by_contra! bad; exact odd ((show n=0 by omega) ▸ h))
  simpa [lift_eq] using (show ∃ he : Realizable (liftLabels S.toList).toFinset,minimumDegree _ he=minimumDegree _ real+1 from ⟨h,eq⟩)

theorem lift_characterization (E : Finset Nat) :
    (Realizable E ∧ 0∈E ∧ 1∈E) ↔ ∃ S,Realizable S ∧ 0∉S ∧ E=lift S := by
  constructor
  · rintro ⟨he,z,o⟩
    obtain ⟨ks,adm,supp,_⟩ := PolynomialSweep.minimumDegree_walk he
    simp only [if_pos z] at adm supp
    obtain ⟨ls,rfl⟩ := every_even_emitting_one_is_lift adm ((supp 1).mpr o)
    have odd := (lift_admissible ls).mp adm
    obtain ⟨p,_,spec⟩ := WalkRealization.walk_to_polynomial false ls odd
    let S := (emissions 1 0 ls).toFinset
    have nz : 0∉S := by rw [show S=(emissions 1 0 ls).toFinset by rfl,emissions_shift 1]; simp
    refine ⟨S,⟨p,spec⟩,nz,?_⟩
    have eq : E=(emissions 0 0 (liftWalk ls)).toFinset :=
      Finset.ext (fun n => (supp n).symm.trans List.mem_toFinset.symm)
    rw [eq,lift_emissions,lift_eq]
  · rintro ⟨S,hs,odd,rfl⟩
    exact ⟨(degree_lift hs odd).choose,Finset.mem_insert_self ..,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩

theorem odd_cap {S : Finset Nat} {r : Nat} (hs : Realizable S) (odd : 0∉S) (cap : ∀ n∈S,n≤2*r) :
    ∀ n∈S,n≤2*r-1 := by
  obtain ⟨U,mem,rfl⟩ := (candidates_exact _ _).mpr ⟨hs,odd,cap⟩
  obtain ⟨sub,real⟩ := Finset.mem_filter.mp mem
  have bound (x) (rx : Reaches U.toList 0 x) : 2*x<2*r :=
    Finset.mem_range.mp (Finset.mem_powerset.mp sub (Finset.mem_toList.mp rx.formal))
  intro n hn
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  obtain ⟨x,y,hx,hy,eq⟩ := ((root_component_criterion _).mp real).2 a ha
  have := bound _ hx
  have := bound _ hy
  omega

def classSets (M : Nat) (p : Finset Nat → Prop) := (cappedSpectra M).filter p
def degreeValue (S : Finset Nat) := if h : Realizable S then minimumDegree S h else 0
def classMax (M : Nat) (p : Finset Nat → Prop) := (classSets M p).sup degreeValue
def oddMaximum (r : Nat) := classMax (2*r-1) (fun S => 0∉S)
def evenMissingOne (r : Nat) := classMax (2*r) (fun S => 0∈S ∧ 1∉S)

private theorem mem_class {S : Finset Nat} {M : Nat} {p : Finset Nat → Prop} :
    S∈classSets M p ↔ (∀ n∈S,n≤M) ∧ Realizable S ∧ p S := by
  rw [classSets,Finset.mem_filter,mem_cappedSpectra]
  simp only [Finset.subset_iff,Finset.mem_range]
  grind

private theorem le_class {S : Finset Nat} {M : Nat} {p : Finset Nat → Prop}
    (hs : Realizable S) (cap : ∀ n∈S,n≤M) (hp : p S) : minimumDegree S hs≤classMax M p := by
  have le := Finset.le_sup (f := degreeValue) (mem_class.mpr ⟨cap,hs,hp⟩)
  simpa [degreeValue,hs,classMax] using le

private theorem le_D {S : Finset Nat} {M : Nat} (hs : Realizable S) (cap : ∀ n∈S,n≤M) :
    minimumDegree S hs≤extremalDegree M := minimumDegree_le_extremalDegree hs (fun n hn =>
      Finset.mem_range.mpr (by have := cap n hn; omega))

theorem even_cap_identity {r : Nat} (pos : 0<r) :
    extremalDegree (2*r)=max (oddMaximum r+1) (evenMissingOne r) := by
  apply le_antisymm
  · apply extremalDegree_le
    intro S hs sub
    have cap (n) (hn : n∈S) : n≤2*r := by have := Finset.mem_range.mp (sub hn); omega
    by_cases z : 0∈S
    · by_cases one : 1∈S
      · obtain ⟨T,ht,odd,e⟩ := (lift_characterization S).mp ⟨hs,z,one⟩
        subst S
        have eq := (degree_lift ht odd).choose_spec
        have tcap (n) (hn : n∈T) : n≤2*r-1 := by
          have up := cap (n+1) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n,hn,rfl⟩)))
          omega
        have comp : minimumDegree T ht≤oddMaximum r := le_class ht tcap odd
        omega
      · exact (le_class hs cap (show 0∈S ∧ 1∉S from ⟨z,one⟩)).trans (le_max_right _ _)
    · have le : minimumDegree S hs≤oddMaximum r := le_class hs (odd_cap hs z cap) z
      omega
  · apply max_le
    · let F := classSets (2*r-1) (fun S => 0∉S)
      have nonempty : F.Nonempty := ⟨{1},mem_class.mpr ⟨by intro n hn; simp at hn; omega,⟨identityPolynomial,identity_spectrum⟩,by simp⟩⟩
      obtain ⟨S,mem,eq⟩ := F.exists_mem_eq_sup nonempty degreeValue
      obtain ⟨cap,hs,odd⟩ := mem_class.mp mem
      obtain ⟨he,deg⟩ := degree_lift hs odd
      have up := le_D he (M := 2*r) (by
        intro n hn
        rcases Finset.mem_insert.mp hn with rfl | hn
        · omega
        rcases Finset.mem_insert.mp hn with rfl | hn
        · omega
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
        have := cap v hv; omega)
      change F.sup degreeValue+1≤_
      rw [eq,degreeValue,dif_pos hs,← deg]
      exact up
    · unfold evenMissingOne classMax
      apply Finset.sup_le
      intro S mem
      obtain ⟨cap,hs,_⟩ := mem_class.mp mem
      simpa [degreeValue,hs] using le_D hs cap

theorem degree_monotone : Monotone extremalDegree := by
  intro M N mn
  apply extremalDegree_le
  intro S hs cap
  exact minimumDegree_le_extremalDegree hs (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_range.mp (cap ha); omega))

theorem successive_error :
    (∀ r,extremalDegree (2*r-1)≤extremalDegree (2*r)) ∧
    (fun r : Nat => ((extremalDegree (2*r)-extremalDegree (2*r-1) : Nat) : ℝ)) =o[atTop]
      (fun r : Nat => (r:ℝ)^2) := by
  refine ⟨fun _ => degree_monotone (Nat.sub_le ..),isLittleO_iff.mpr ?_⟩
  intro ε he
  obtain ⟨K,small⟩ := eventually_atTop.mp (EvenShadow.odd_comparison_uniform (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop (max 1 K)] with r hr
  obtain ⟨E,mem,h,degree⟩ := extremalDegree_attained (by omega : 0<2*r)
  obtain ⟨S,hs,z,cap,diff⟩ := small (2*r) (by omega) E h (fun n hn => by
    have := Finset.mem_range.mp (((mem_cappedSpectra _ _).mp mem).1 hn); omega)
  have up : (minimumDegree S hs : ℝ) ≤ extremalDegree (2*r-1) := by exact_mod_cast le_D hs (odd_cap hs z cap)
  have mono := degree_monotone (show 2*r-1≤2*r by omega)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ)≤↑(extremalDegree (2*r)-extremalDegree (2*r-1))),
    abs_of_nonneg (sq_nonneg (r:ℝ)),Nat.cast_sub mono]
  rw [← degree] at diff
  push_cast at diff
  nlinarith

end
end HiddenDegree.ParityExtrema
