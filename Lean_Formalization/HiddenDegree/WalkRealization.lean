import HiddenDegree.BranchProfile
import HiddenDegree.EventProfile
import HiddenDegree.OrderedRealization
import HiddenDegree.PolynomialSweep

/-! The inverse construction in Proposition 2.1. A separate birth at zero
accounts for the leftmost minimum of an even polynomial. -/
namespace HiddenDegree.WalkRealization
open PolynomialFibers CriticalLevels Walk CriticalMatching BranchProfile EventProfile
noncomputable section

private def realPairs (qs : List (Nat × Nat)) : List (ℝ × ℝ) :=
  qs.map fun p => ((p.1:ℝ),(p.2:ℝ))

private def values (even : Bool) (qs : List (Nat × Nat)) :=
  if even then 0 :: highLowValues qs else highLowValues qs

private def births (even : Bool) (qs : List (Nat × Nat)) :=
  if even then 0 :: qs.map Prod.fst else qs.map Prod.fst

private theorem values_length (qs : List (Nat × Nat)) :
    (highLowValues qs).length = 2 * qs.length := by
  induction qs with
  | nil => rfl
  | cons p ps ih =>
    change (p.2 :: p.1 :: highLowValues ps).length = _
    simp only [List.length_cons,ih]; omega

private def FinalDescent (vs : List Nat) := ∀ i (hi : i+1 < vs.length),
    i+2 = vs.length → vs[i+1] < vs[i]'(by omega)

private theorem descent_cons (v : Nat) (vs : List Nat) (two : 2 ≤ vs.length)
    (desc : FinalDescent vs) : FinalDescent (v::vs) := by
  intro i hi eq
  cases i with
  | zero => simp only [List.length_cons] at eq; omega
  | succ i =>
    exact desc i (by simp only [List.length_cons] at hi; omega)
      (by simp only [List.length_cons] at eq; omega)

private theorem descent_pairs (qs : List (Nat × Nat)) (strict : ∀ p ∈ qs, p.1 < p.2) :
    FinalDescent (highLowValues qs) := by
  induction qs with
  | nil => intro i hi; simp [highLowValues] at hi
  | cons p ps ih =>
    cases ps with
    | nil =>
      intro i hi eq
      have h := strict p (by simp)
      have : i = 0 := by simp [highLowValues] at eq; omega
      subst i; exact h
    | cons q qs =>
      have two : 2 ≤ (highLowValues (q::qs)).length := by rw [values_length]; simp
      apply descent_cons p.2 (p.1 :: highLowValues (q::qs)) (by simp; omega)
      apply descent_cons _ _ two
      exact ih (fun t ht => strict t (by simp [ht]))

private theorem cast_peaks (qs : List (Nat × Nat)) :
    (highLowValues qs).map (fun n : Nat => (n:ℝ)) = peaksAndValleys (realPairs qs) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact congrArg (fun t => (q.2:ℝ) :: (q.1:ℝ) :: t) ih

private theorem turns_of_alternating (qs : List (Nat × Nat))
    (alt : Alternates true (highLowValues qs)) (a b : ℝ) (ab : a < b)
    (endAbove : ∀ q ∈ qs, (q.1:ℝ) < b)
    (start : ∀ q rest, qs = q::rest → a < (q.2:ℝ)) :
    orderedTurns a b (realPairs qs) := by
  induction qs generalizing a with
  | nil => exact ab
  | cons q qs ih =>
    refine ⟨start q qs rfl,?_,?_⟩
    · change (q.1:ℝ) < (q.2:ℝ)
      exact_mod_cast (show q.1 < q.2 from alt.1)
    ·
      cases qs with
      | nil => exact endAbove q (by simp)
      | cons r rs =>
        apply ih alt.2.2 (q.1:ℝ) (endAbove _ (by simp)) (fun p hp => endAbove p (by simp [hp]))
        intro p rest eq
        cases eq
        exact_mod_cast (show q.1 < r.2 from alt.2.1)

/-- Count the whole fiber of the polynomial constructed from the ordered
valleys and peaks, including at any shared ordinate of multiple extrema. -/
theorem realize_pairs (even : Bool) (qs : List (Nat × Nat))
    (strict : ∀ q ∈ qs, q.1 < q.2) (alt : Alternates true (highLowValues qs)) :
    ∃ p : RealPolynomial, p.val.natDegree = (if even then 2 else 1) + 2*qs.length ∧
      ∀ y : ℝ, (fiberCount p y : ℤ) = (if even then 0 else 1) +
        weightSum y (births even qs) - weightSum y (qs.map Prod.snd) := by
  classical
  have alternating : Alternates (!even) (values even qs) := by
    cases even with
    | false => exact alt
    | true =>
      cases qs with
      | nil => trivial
      | cons q qs =>
        have h := strict q (by simp)
        exact ⟨by change 0 < q.2; omega,alt⟩
  have last : FinalDescent (values even qs) := by
    cases even with
    | false => exact descent_pairs qs strict
    | true =>
      cases qs with
      | nil => intro i hi; simp [values,highLowValues] at hi
      | cons q qs =>
        apply descent_cons 0 _ _ (descent_pairs _ strict)
        rw [values_length]; simp
  obtain ⟨p,xs,degree,order,crit,images,positive⟩ :=
    realize_alternating_list _ _ alternating last
  have deg : p.val.natDegree = (if even then 2 else 1) + 2*qs.length := by
    cases even <;> simp [values,values_length] at degree ⊢ <;> omega
  refine ⟨p,deg,?_⟩
  intro y
  let rs := realPairs qs
  let levels := insert y (insert (0:ℝ) ((rs.map Prod.fst).toFinset ∪ (rs.map Prod.snd).toFinset))
  obtain ⟨u,v,uv,inside,enclosed,left,right⟩ := enclose_oriented_fiber p positive.le xs y levels
  have count := ordered_branch_count p y xs order uv inside (fun t _ _ ht => (crit t).mp ht)
  rw [enclosed,images] at count
  change fiberCount p y = _ at count
  have rightY := right y (by simp [levels])
  have lower (q : Nat × Nat) (hq : q ∈ qs) : (q.1:ℝ) ∈ levels := by
    have h : ((q.1:ℝ),(q.2:ℝ)) ∈ rs := List.mem_map_of_mem hq
    have l := List.mem_map_of_mem (f := Prod.fst) h
    simp [levels,l]
  have upper (q : Nat × Nat) (hq : q ∈ qs) : (q.2:ℝ) ∈ levels := by
    have h : ((q.1:ℝ),(q.2:ℝ)) ∈ rs := List.mem_map_of_mem hq
    have l := List.mem_map_of_mem (f := Prod.snd) h
    simp [levels,l]
  have endAbove : ∀ q ∈ qs, (q.1:ℝ) < p.val.eval v := fun q h => right _ (lower q h)
  cases even with
  | false =>
    have he : ¬ Even p.val.natDegree := by rw [deg]; simp [Nat.even_iff]
    simp only [he,if_false] at left
    have leftY := left y (by simp [levels])
    have turns := turns_of_alternating qs alt _ _ (leftY.trans rightY) endAbove
      (fun q rest eq => left _ (upper q (by simp [eq])))
    have trace := trace_high_low y _ _ _ rightY turns
    simp only [values,Bool.false_eq_true,if_false,cast_peaks] at count
    rw [count,trace]
    simp [below,leftY,births,weightSum,realPairs,List.map_map,Function.comp_def,eventWeight,weight]
  | true =>
    have he : Even p.val.natDegree := by rw [deg]; simp [Nat.even_iff]
    simp only [he,if_true] at left
    have leftY := left y (by simp [levels])
    have turns := turns_of_alternating qs alt 0 _ (right 0 (by simp [levels])) endAbove (by
      intro q rest eq
      have h := strict q (by simp [eq])
      exact_mod_cast (show 0 < q.2 by omega))
    have trace := trace_initial_minimum y _ 0 _ _ leftY rightY turns
    simp only [values,if_true,List.map_cons,Nat.cast_zero,cast_peaks] at count
    rw [count,trace]
    simp [births,weightSum,realPairs,List.map_map,Function.comp_def,eventWeight,weight]

private theorem weightSum_perm {a b : List Nat} (h : a.Perm b) (y : ℝ) :
    weightSum y a = weightSum y b := (h.map (weight y)).sum_eq

/-- Every admissible walk has an actual real polynomial of degree exactly
one plus its total variation. At all real ordinates the distinct fiber
cardinality agrees with the walk's event profile. -/
theorem walk_to_polynomial_profile (even : Bool) (ks : List Nat)
    (adm : if even then EvenAdmissible ks else OddAdmissible ks) :
    ∃ p : RealPolynomial, p.val.natDegree = 1 + length 0 ks ∧
      ∀ y : ℝ, fiberCount p y = walkProfile (if even then 0 else 1) 0 0 ks y := by
  have matched : ∃ ps : List (Nat × Nat), (∀ t ∈ ps, t.1 < t.2) ∧
      (if even then 2 else 1) + 2*ps.length = 1+length 0 ks ∧
      (births even ps).Perm (birthLevels 0 0 ks) ∧
      ps.map Prod.snd = deathLevels 0 0 ks := by
    cases even with
    | false =>
      obtain ⟨ps,hs,hl,hb,hd⟩ := odd_matching adm
      exact ⟨ps,hs,by simp only [Bool.false_eq_true,if_false,hl],List.perm_iff_count.mpr hb,hd⟩
    | true =>
      cases ks with
      | nil => have h := adm.1; contradiction
      | cons k ks =>
        obtain ⟨ps,hs,hl,hb,hd⟩ := even_matching adm
        exact ⟨ps,hs,by simp only [if_true]; omega,List.perm_iff_count.mpr hb,hd⟩
  obtain ⟨ps,strict,len,birth,death⟩ := matched
  obtain ⟨qs,perm,alt⟩ := order_critical_values ps strict
  obtain ⟨p,deg,counts⟩ := realize_pairs even qs (fun t ht => strict t (perm.mem_iff.mp ht)) alt
  have hp : (births even qs).Perm (births even ps) := by
    cases even with
    | false => exact perm.map Prod.fst
    | true => exact (perm.map Prod.fst).cons 0
  have hd : (qs.map Prod.snd).Perm (deathLevels 0 0 ks) := death ▸ perm.map Prod.snd
  refine ⟨p,by rwa [perm.length_eq,len] at deg,?_⟩
  intro y
  have H := counts y
  rw [weightSum_perm (hp.trans birth) y,weightSum_perm hd y] at H
  have profile := walkProfile_event_balance (if even then 0 else 1) 0 0 ks y
  cases even <;> simp at H profile ⊢ <;> omega

theorem walk_to_polynomial (even : Bool) (ks : List Nat)
    (adm : if even then EvenAdmissible ks else OddAdmissible ks) :
    ∃ p : RealPolynomial, p.val.natDegree = 1 + length 0 ks ∧
      spectrum p = (emissions (if even then 0 else 1) 0 ks).toFinset := by
  obtain ⟨p,deg,count⟩ := walk_to_polynomial_profile even ks adm
  refine ⟨p,deg,?_⟩
  ext n
  rw [mem_spectrum,List.mem_toFinset]
  constructor
  · rintro ⟨y,rfl⟩
    rw [count]
    exact profile_mem_emissions _ 0 0 ks y
  · intro hn
    obtain ⟨y,_,eq⟩ := (emitted_iff_profile _ 0 0 ks n).mp hn
    exact ⟨y,(count y).trans eq⟩

/-- Representation of an actual (unnormalized) set of cardinalities. -/
def Represents (S : Finset Nat) (ks : List Nat) : Prop :=
  (if 0 ∈ S then EvenAdmissible ks else OddAdmissible ks) ∧
    (emissions (if 0 ∈ S then 0 else 1) 0 ks).toFinset = S

theorem representing_polynomial {S : Finset Nat} {ks : List Nat} (h : Represents S ks) :
    ∃ p : RealPolynomial, p.val.natDegree = 1+length 0 ks ∧ spectrum p = S := by
  obtain ⟨p,deg,hs⟩ := walk_to_polynomial (decide (0 ∈ S)) ks (by simpa using h.1)
  exact ⟨p,deg,(by simpa using hs : spectrum p = _).trans h.2⟩

/-- Proposition 2.1, realizability equivalence in both degree parities. -/
theorem realizable_iff_represents (S : Finset Nat) : Realizable S ↔ ∃ ks, Represents S ks := by
  constructor
  · intro h
    obtain ⟨ks,adm,hs,_⟩ := PolynomialSweep.minimumDegree_walk h
    exact ⟨ks,adm,Finset.ext (fun n => List.mem_toFinset.trans (hs n))⟩
  · rintro ⟨ks,h⟩
    obtain ⟨p,_,eq⟩ := representing_polynomial h
    exact ⟨p,eq⟩

/-- Proposition 2.1, the minimum degree equals one plus the least length
over all representing walks. Realizability supplies an actual minimizer. -/
theorem minimumDegree_eq_one_add_shortest {S : Finset Nat} (h : Realizable S) :
    minimumDegree S h = 1 + sInf {n : Nat | ∃ ks, Represents S ks ∧ length 0 ks = n} := by
  let costs : Set Nat := {n | ∃ ks, Represents S ks ∧ length 0 ks = n}
  obtain ⟨ks,adm,hs,cost⟩ := PolynomialSweep.minimumDegree_walk h
  have rep : Represents S ks := ⟨adm,Finset.ext (fun n => List.mem_toFinset.trans (hs n))⟩
  have mem : length 0 ks ∈ costs := ⟨ks,rep,rfl⟩
  have minmem := Nat.sInf_mem (s := costs) ⟨_,mem⟩
  obtain ⟨best,represented,hm⟩ := minmem
  obtain ⟨p,deg,spec⟩ := representing_polynomial represented
  have le := minimumDegree_le h p spec
  have lower := Nat.sInf_le (s := costs) mem
  change minimumDegree S h = 1 + sInf costs
  omega

end
end HiddenDegree.WalkRealization
