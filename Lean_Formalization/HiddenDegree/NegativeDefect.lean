import HiddenDegree.Sensitivity
import HiddenDegree.EvenShadow

/-! The maximum magnitude of a negative entry defect, for all large caps. -/
namespace HiddenDegree.NegativeDefect
open Walk MidpointGraphs PolynomialBounds PolynomialFibers PolynomialConsequences EvenShadow
open CollapseComparison CollapseFamily FigureTwo Filter Asymptotics
open scoped Classical
noncomputable section

def values (M : Nat) (entries : Nat → Prop) : Set Nat :=
  insert 0 {n | ∃ (A : List Nat) (h : OddWalkRealizable A) (u : Nat) (_ : 0<u)
    (reach : Reaches A 0 u), entries u ∧ (∀ a∈augmentedSpectrum A u, a≤M) ∧
    n = Sensitivity.degree A h + 1 - minimumDegree _ (augment_accessible h reach).2}

def maximum (M : Nat) (entries : Nat → Prop) := sSup (values M entries)

private theorem pointwise {M n : Nat} {p : Nat → Prop} (mem : n∈values M p) :
    n ≤ 2 + M*M + 4*M*(M+1) := by
  rcases mem with rfl | ⟨A,h,u,_,reach,_,cap,rfl⟩
  · omega
  have ca (a) (ha : a∈A) : 2+a≤M := by
    apply cap
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨1+a,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),by omega⟩
  have c (a) (ha : a∈A) : a≤2*M := by have := ca a ha; omega
  have sub : A.toFinset ⊆ Finset.range M := fun a ha =>
    Finset.mem_range.mpr (by have := ca a (List.mem_toFinset.mp ha); omega)
  have card : A.toFinset.card ≤ M := by simpa using Finset.card_le_card sub
  have bill : independentWitnessCost A ≤ M*M := by
    rw [independentWitnessCost,Walk.bill,Finset.sum_map_toList]
    calc _ ≤ ∑ _a∈A.toFinset,M := Finset.sum_le_sum (fun _ ha => Sensitivity.capped_cost h c (List.mem_toFinset.mp ha))
         _ = A.toFinset.card*M := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ card
  have degree := (Sensitivity.error_bounds A h c).2
  have growth := Nat.mul_le_mul_left (4*M) (rothNumberNat_le (M+1))
  omega

theorem attained (M : Nat) (p : Nat → Prop) : maximum M p ∈ values M p :=
  Nat.sSup_mem ⟨0,Or.inl rfl⟩ ⟨_,fun _ hn => pointwise hn⟩

theorem upper {M : Nat} (positive : 0<M) (p : Nat → Prop) : maximum M p ≤ 11*M^2 := by
  have bound := pointwise (attained M p)
  nlinarith [Nat.mul_le_mul_left M (show 1≤M by omega)]

theorem family_maximum {q : Nat} (hq : 0<q) :
    (originalSpectrum q).sup id + 1 = 32*q+2 := by
  have mem : 32*q+1∈originalSpectrum q :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨32*q,(mem_original ..).mpr (by omega),by omega⟩)
  have lo := Finset.le_sup (f := id) mem
  have hi : (originalSpectrum q).sup id ≤ 32*q+1 := Finset.sup_le (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have h := (mem_original ..).mp ha
    dsimp
    omega)
  change 32*q+1 ≤ _ at lo
  omega

private theorem family_entry_set (q : Nat) :
    augmentedSpectrum (original q) 5 = entrySpectrum q := by
  ext n
  simp only [augmentedSpectrum,entrySpectrum,actualOddLabels,Finset.mem_insert,Finset.mem_image,
    List.mem_toFinset,List.mem_map]
  grind

private theorem family_entry_cap {q : Nat} (hq : 0<q) (a : Nat) (h : a∈entrySpectrum q) :
    a≤32*q+2 := by
  simp only [entrySpectrum,Finset.mem_insert,List.mem_toFinset,List.mem_map] at h
  rcases h with rfl | rfl | ⟨b,hb,rfl⟩ <;> first | omega | have := (mem_original ..).mp hb; omega

private theorem degree_congr {S T : Finset Nat} (eq : S=T) (s : Realizable S) (t : Realizable T) :
    minimumDegree S s = minimumDegree T t := by subst T; rfl

theorem lower {M : Nat} (large : 320≤M) {p : Nat → Prop} (five : p 5) :
    M^2 ≤ 200*maximum M p := by
  let q := (M-2)/32
  have big : 9≤q := by dsimp [q]; omega
  have pos : 0<q := by omega
  have room : 32*q+2≤M := by dsimp [q]; omega
  have scale : M≤40*q := by dsimp [q]; omega
  have reach : Reaches (original q) 0 5 := (original_component pos 5).mpr ((mem_core ..).mpr (by omega))
  let ha := original_realizable pos
  let he := (augment_accessible ha reach).2
  let loss := Sensitivity.degree (original q) ha + 1 - minimumDegree _ he
  have feasible : loss∈values M p := Or.inr ⟨_,ha,5,by decide,reach,five,
    fun a h => (family_entry_cap pos a (family_entry_set q ▸ h)).trans room,rfl⟩
  have best : loss ≤ maximum M p := le_csSup ⟨_,fun _ hn => pointwise hn⟩ feasible
  obtain ⟨e,neg⟩ := negative_entry_defect big
  have same := degree_congr (family_entry_set q) he e
  have loss_bound : 8*q^2 ≤ loss := by
    change 8*q^2 ≤ minimumDegree (originalSpectrum q) _ + 1 - minimumDegree _ he
    rw [same]
    have intBound : ((8*q^2 : Nat) : ℤ) ≤ (minimumDegree _ (original_real pos) : ℤ)+1 - minimumDegree _ e := by
      push_cast
      linarith
    omega
  calc M^2 ≤ (40*q)^2 := Nat.pow_le_pow_left scale 2
       _ = 200*(8*q^2) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (loss_bound.trans best)

private theorem rates {f g : Nat → Nat} (a b : Nat)
    (h : ∀ n, 320≤n → f n ≤ a*g n ∧ g n ≤ b*f n) :
    (fun n => (f n : ℝ)) =Θ[atTop] (fun n => (g n : ℝ)) := by
  constructor
  · apply isBigO_iff.mpr
    refine ⟨a,eventually_atTop.mpr ⟨320,fun n hn => ?_⟩⟩
    simp only [RCLike.norm_natCast]
    exact_mod_cast (h n hn).1
  · apply isBigO_iff.mpr
    refine ⟨b,eventually_atTop.mpr ⟨320,fun n hn => ?_⟩⟩
    simp only [RCLike.norm_natCast]
    exact_mod_cast (h n hn).2

/-- The inclusive-cap maximum has quadratic order, both unrestricted and
when the entry parameter is fixed at five. -/
theorem maximum_order (p : Nat → Prop) (five : p 5) :
    (fun M => (maximum M p : ℝ)) =Θ[atTop] (fun M : Nat => (M : ℝ)^2) := by
  simpa only [Nat.cast_pow] using
    (rates (f := fun M => maximum M p) (g := fun M => M^2) 11 200
      (fun M hm => ⟨upper (by omega) p,lower hm five⟩))

def cap (n : Nat) := 32*(n+2)+2
def before (n : Nat) := minimumDegree _ (original_real (q := n+2) (by omega))
def after (n : Nat) := minimumDegree _ (inserted_real (q := n+2) (by omega))
def entry (n : Nat) := minimumDegree _ (entry_degree_bounds (q := n+2) (by omega)).choose

theorem cap_tends_to_infinity : Tendsto cap atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  exact ⟨k,fun n hn => by dsimp [cap]; omega⟩

theorem collapse_orders :
    ((fun n => (before n : ℝ)) =Θ[atTop] (fun n => (cap n : ℝ)^2)) ∧
    ((fun n => (after n : ℝ)) =Θ[atTop] (fun n => (cap n : ℝ))) ∧
    ((fun n => (entry n : ℝ)) =Θ[atTop] (fun n => (cap n : ℝ))) := by
  refine ⟨?_,rates 3 2 ?_,rates 3 1 ?_⟩
  · simp only [← Nat.cast_pow]
    apply rates 1 128
    intro n _
    have h := original_degree (q := n+2) (by omega)
    change before n = _ at h
    dsimp [cap]
    split_ifs at h <;> constructor <;> nlinarith
  · intro n _
    have h := inserted_degree_bounds (q := n+2) (by omega)
    change _ ≤ after n ∧ after n ≤ _ at h
    dsimp [cap]
    omega
  · intro n _
    have h := (entry_degree_bounds (q := n+2) (by omega)).choose_spec
    change _ ≤ entry n ∧ entry n ≤ _ at h
    dsimp [cap]
    omega

end
end HiddenDegree.NegativeDefect
