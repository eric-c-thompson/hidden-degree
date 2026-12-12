import HiddenDegree.InaccessibleCharging

/-! A finite, uniform bound on the compulsory witness cost, including inaccessible heights. -/
namespace HiddenDegree.GlobalWitness
open Walk TentWeights InaccessibleCharging MidpointGraphs
open scoped Classical
noncomputable section

theorem packing (r : Nat) (U : Finset Nat) (inside : ∀ x∈U,x≤r) :
    2*(∑ m∈U,tent r (2*m)) + U.card*U.card ≤ 2*U.card*r+1 := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases nonempty : U.Nonempty
    · let a := U.min' nonempty
      let z := U.max' nonempty
      have ha : a∈U := U.min'_mem _
      have hz : z∈U := U.max'_mem _
      have bounds (x) (hx : x∈U) : a≤x ∧ x≤z := ⟨U.min'_le _ hx,U.le_max' _ hx⟩
      have ar := inside _ ha
      have zr := inside _ hz
      have span := Finset.card_le_card (show U ⊆ Finset.Icc a z from fun x hx => Finset.mem_Icc.mpr (bounds x hx))
      rw [Nat.card_Icc] at span
      by_cases eq : a=z
      · have single : U={a} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx => by have := bounds x hx; omega,fun e => e ▸ ha⟩
        rw [single]
        simp [tent]
        omega
      · let V := (U.erase a).erase z
        have za : z∈U.erase a := Finset.mem_erase.mpr ⟨Ne.symm eq,hz⟩
        have sub : V ⊂ U := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset ha)
        have mid := ih V sub (fun x hx => inside x (sub.1 hx))
        have ca := Finset.card_erase_add_one ha
        have cz := Finset.card_erase_add_one za
        have card : U.card=V.card+2 := by dsimp [V]; omega
        have sa := Finset.sum_erase_add _ (fun m => tent r (2*m)) ha
        have sz := Finset.sum_erase_add _ (fun m => tent r (2*m)) za
        have sumEq : (∑ m∈U,tent r (2*m)) = (∑ m∈V,tent r (2*m))+tent r (2*a)+tent r (2*z) := by
          change (∑ m∈U,tent r (2*m)) =
            (∑ m∈(U.erase a).erase z,tent r (2*m))+tent r (2*a)+tent r (2*z)
          simp only [← sa,← sz]
          ac_rfl
        have ends : tent r (2*a)+tent r (2*z)+2*(V.card+1) ≤ 2*r := by
          unfold tent
          omega
        rw [sumEq,card]
        nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

private theorem sum_disjoint_le {P Q I : Finset Nat} (f : Nat → Nat) (disj : Disjoint P Q)
    (p : P ⊆ I) (q : Q ⊆ I) :
    (∑ s∈P,f s) + (∑ s∈Q,f s) ≤ ∑ s∈I,f s := by
  rw [← Finset.sum_union disj]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset p q)

theorem tent_budgets {A : List Nat} {r : Nat} (h : OddWalkRealizable A)
    (top : 2*r∈A) (cap : ∀ a∈A,a≤2*r) :
    let k := (holes A).card
    let W := independentWitnessCost A
    let J := ∑ m∈holes A,tent r (2*m)
    W+r*k ≤ r*r ∧ 4*W+k*k ≤ 2*(r*r)+2*k*r+3 ∧
    ((∃ s∈A,s%2=1) → 2*W ≤ 2*((r*r+1)/2)+J) ∧ ((¬∃ s∈A,s%2=1) → 2*W≤r*r) := by
  classical
  let I := Finset.range (2*r+1)
  let O := (Finset.range r).image (fun i => 2*i+1)
  have odd (s) : s∈O ↔ s≤2*r ∧ s%2=1 := by
    constructor
    · rintro hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      have := Finset.mem_range.mp hi
      omega
    · rintro ⟨hi,ho⟩
      exact Finset.mem_image.mpr ⟨s/2,Finset.mem_range.mpr (by omega),by omega⟩
  have oi : O ⊆ I := fun s hs => Finset.mem_range.mpr (by have := (odd s).mp hs; omega)
  have os : (∑ s∈O,tent r s)=(r*r+1)/2 := by
    change (∑ s∈(Finset.range r).image _,tent r s)=_
    rw [Finset.sum_image]
    · exact odd_tent_sum r
    · intro x _ y _ eq; change 2*x+1=2*y+1 at eq; omega
  have ai : A.toFinset ⊆ I := fun s hs => Finset.mem_range.mpr (by have := cap s (List.mem_toFinset.mp hs); omega)
  have bill : independentWitnessCost A = ∑ s∈A.toFinset,witnessCost A s := by
    rw [independentWitnessCost,Walk.bill,Finset.sum_map_toList]
  have cost (s) (hs : s∈A.toFinset) := cost_le_tent h cap (List.mem_toFinset.mp hs)
  have wb := Finset.sum_le_sum cost
  rw [← bill] at wb
  have disjoint : Disjoint A.toFinset (absent A r) := Finset.disjoint_left.mpr (fun x hx ha =>
    (Finset.mem_filter.mp ha).2 (List.mem_toFinset.mp hx))
  have total := sum_disjoint_le (tent r) disjoint ai (Finset.filter_subset _ _)
  change _ ≤ ∑ s∈Finset.range (2*r+1),tent r s at total
  rw [all_tent_sum] at total
  have lost := total_absent h top cap
  let U := holes A
  have formal (m) (hm : m∈U) : 2*m∈A := (mem_formalVertices ..).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hm).1)
  have pack := packing r U (fun m hm => by have := cap _ (formal m hm); omega)
  dsimp only
  refine ⟨by omega,?_⟩
  have casesBound : ((∃ s∈A,s%2=1) → 2*independentWitnessCost A ≤ 2*((r*r+1)/2)+(∑ m∈U,tent r (2*m))) ∧
      ((¬∃ s∈A,s%2=1) → 2*independentWitnessCost A ≤ r*r) := by
    by_cases has : ∃ s∈A,s%2=1
    · refine ⟨fun _ => ?_,fun no => False.elim (no has)⟩
      let P := A.toFinset ∩ O
      let D := U.image (2*·)
      have psub : P ⊆ O := Finset.inter_subset_right
      have dsum : (∑ s∈D,tent r s)=∑ m∈U,tent r (2*m) :=
        Finset.sum_image (fun x _ y _ eq => by change 2*x=2*y at eq; omega)
      have disj : Disjoint P (absentOdd A r) := Finset.disjoint_left.mpr (fun s hs ht =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2 (List.mem_toFinset.mp (Finset.mem_inter.mp hs).1))
      have small : absentOdd A r ⊆ O := by
        intro s hs
        obtain ⟨b,o⟩ := Finset.mem_filter.mp hs
        have sb := Finset.mem_range.mp (Finset.mem_filter.mp b).1
        exact (odd s).mpr ⟨by omega,o⟩
      have oddBudget := sum_disjoint_le (tent r) disj psub small
      rw [os] at oddBudget
      have pay := odd_absent h top cap has
      change (∑ m∈U,tent r (2*m)) ≤ _ at pay
      have pd : P ∪ D ⊆ A.toFinset := by
        intro s hs
        rcases Finset.mem_union.mp hs with hp | hd
        · exact (Finset.mem_inter.mp hp).1
        · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hd
          exact List.mem_toFinset.mpr (formal _ hm)
      have reduce := Finset.sum_subset (f := witnessCost A) pd (by
        intro s hs out
        have hm := List.mem_toFinset.mp hs
        have par : s%2=0 := by
          by_contra e
          exact out (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hs,(odd s).mpr ⟨cap _ hm,by omega⟩⟩))
        have eq : 2*(s/2)=s := by omega
        have vx : s/2 ∈ vertices A := by
          by_contra e
          have hole : s/2∈U := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (mem_formalVertices.mpr (by rwa [eq])),e⟩
          exact out (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s/2,hole,eq⟩))
        simpa [eq] using witnessCost_double (mem_vertices.mp vx))
      rw [← bill] at reduce
      have lim := Finset.sum_le_sum (s := P∪D) (fun s hs => cost s (pd hs))
      have disPD : Disjoint P D := Finset.disjoint_left.mpr (by
        intro s hp hd
        have o := ((odd s).mp (psub hp)).2
        obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hd
        omega)
      have both := Finset.sum_union (f := tent r) disPD
      rw [dsum] at both
      omega
    · refine ⟨fun yes => False.elim (has yes),fun _ => ?_⟩
      have disj : Disjoint A.toFinset O := Finset.disjoint_left.mpr (fun s hs ho => has ⟨s,List.mem_toFinset.mp hs,((odd s).mp ho).2⟩)
      have lim := sum_disjoint_le (tent r) disj ai oi
      change _ ≤ ∑ s∈Finset.range (2*r+1),tent r s at lim
      rw [os,all_tent_sum] at lim
      omega
  refine ⟨?_,casesBound⟩
  change 4*independentWitnessCost A+U.card*U.card ≤ 2*(r*r)+2*U.card*r+3
  by_cases odd : ∃ s∈A,s%2=1
  · have := casesBound.1 odd
    omega
  · have := casesBound.2 odd
    omega

theorem cost_inequalities {A : List Nat} {r : Nat} (h : OddWalkRealizable A)
    (top : 2*r∈A) (cap : ∀ a∈A,a≤2*r) :
    let k := (holes A).card
    let W := independentWitnessCost A
    W+r*k ≤ r*r ∧ 4*W+k*k ≤ 2*(r*r)+2*k*r+3 :=
  ⟨(tent_budgets h top cap).1,(tent_budgets h top cap).2.1⟩

theorem envelope_maximum :
    let f := fun z : ℝ => min (1-z) (1/2+z/2-z^2/4)
    let t := 3-Real.sqrt 7
    t∈Set.Icc (0:ℝ) 1 ∧ f t=Real.sqrt 7-2 ∧ ∀ z∈Set.Icc (0:ℝ) 1,f z≤Real.sqrt 7-2 := by
  let t := 3-Real.sqrt 7
  have sq := Real.sq_sqrt (show (0:ℝ)≤7 by norm_num)
  have rt := Real.sqrt_nonneg 7
  have b : t∈Set.Icc (0:ℝ) 1 := by constructor <;> dsimp [t] <;> nlinarith
  have l : 1-t=Real.sqrt 7-2 := by dsimp [t]; ring
  have u : 1/2+t/2-t^2/4=Real.sqrt 7-2 := by dsimp [t]; nlinarith
  refine ⟨b,show min (1-t) (1/2+t/2-t^2/4)=_ by rw [l,u,min_self],?_⟩
  intro z hz
  by_cases big : t≤z
  · exact (min_le_left ..).trans (by linarith)
  · have prod := mul_nonneg (sub_nonneg.mpr (le_of_not_ge big)) (show 0≤2-t-z by linarith [hz.2,b.2])
    exact (min_le_right ..).trans (by nlinarith)

theorem coefficient_bound {A : List Nat} {r : Nat} (h : OddWalkRealizable A)
    (top : 2*r∈A) (cap : ∀ a∈A,a≤2*r) :
    (independentWitnessCost A : ℝ) ≤ (Real.sqrt 7-2)*(r : ℝ)^2+1 := by
  let k : ℝ := (holes A).card
  let R : ℝ := r
  let W : ℝ := independentWitnessCost A
  obtain ⟨b₁,b₂⟩ := cost_inequalities h top cap
  have low : W+R*k ≤ R*R := by dsimp [W,R,k]; exact_mod_cast b₁
  have high : 4*W+k*k ≤ 2*(R*R)+2*k*R+3 := by dsimp [W,R,k]; exact_mod_cast b₂
  have sq := Real.sq_sqrt (show (0:ℝ)≤7 by norm_num)
  have rt := Real.sqrt_nonneg 7
  have two : (2:ℝ) ≤ Real.sqrt 7 := by nlinarith
  have rp : 0≤R := Nat.cast_nonneg r
  change W ≤ (Real.sqrt 7-2)*R^2+1
  by_cases big : (3-Real.sqrt 7)*R ≤ k
  · nlinarith [mul_le_mul_of_nonneg_left big rp]
  · have nonneg : 0 ≤ 2*R-((3-Real.sqrt 7)*R+k) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr two) rp]
    have comp := mul_nonneg (sub_nonneg.mpr (le_of_not_ge big)) nonneg
    nlinarith [show (Real.sqrt 7)^2*R^2=7*R^2 by rw [sq]]

end
end HiddenDegree.GlobalWitness
