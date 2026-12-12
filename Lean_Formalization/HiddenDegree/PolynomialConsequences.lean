import HiddenDegree.WalkRealization
import HiddenDegree.PolynomialBounds
import HiddenDegree.FigureTwoSamples

namespace HiddenDegree.PolynomialConsequences
open PolynomialFibers PolynomialBounds Walk WalkRealization CollapseComparison FigureTwo
noncomputable section

private theorem actual_support {A ks : List Nat} (hs : ∀ n, n ∈ emissions 0 0 ks ↔ n ∈ A) :
    (emissions 1 0 ks).toFinset = actualOddLabels A := by
  rw [emissions_shift]
  ext n
  simp only [actualOddLabels,List.mem_toFinset,List.mem_map,hs]

theorem odd_spectrum_realizable {A : List Nat} (h : OddWalkRealizable A) :
    Realizable (actualOddLabels A) := by
  obtain ⟨ks,adm,supp⟩ := h
  obtain ⟨p,_,spec⟩ := walk_to_polynomial false ks adm
  exact ⟨p,spec.trans (actual_support supp)⟩

theorem root_component_realizability (A : List Nat) :
    Realizable (actualOddLabels A) ↔
      0 ∈ A ∧ ∀ s ∈ A, ∃ x y, Reaches A 0 x ∧ Reaches A 0 y ∧ x+y=s := by
  rw [← root_component_criterion]
  constructor
  · rintro ⟨p,hs⟩
    obtain ⟨ks,adm,supp,_⟩ := odd_polynomial_walk p A hs
    exact ⟨ks,adm,supp⟩
  · exact odd_spectrum_realizable

/-- For any realizable normalized odd label set, the two attained optima
agree. The realization hypothesis is purely graph-theoretic. -/
theorem odd_minimum_degree {A : List Nat} (h : OddWalkRealizable A) :
    minimumDegree (actualOddLabels A) (odd_spectrum_realizable h) = minimum A h := by
  apply Nat.le_antisymm
  · obtain ⟨ks,adm,cost,supp⟩ := minimum_attained h
    obtain ⟨p,deg,spec⟩ := walk_to_polynomial false ks adm
    exact (minimumDegree_le _ p (spec.trans (actual_support supp))).trans_eq (deg.trans cost)
  · obtain ⟨p,spec,deg⟩ := minimumDegree_attained (odd_spectrum_realizable h)
    obtain ⟨ks,adm,supp,cost⟩ := odd_polynomial_walk p A spec
    exact (Nat.sInf_le (s := walkCosts A) ⟨ks,adm,rfl,supp⟩).trans (cost.trans_eq deg)

def originalSpectrum (q : Nat) := actualOddLabels (original q)

theorem enlarged_is_insert (q : Nat) :
    actualOddLabels (enlarged q) = insert 5 (originalSpectrum q) := by
  simp [enlarged,originalSpectrum,actualOddLabels]

theorem five_is_new (q : Nat) : 5 ∉ originalSpectrum q := by
  intro h
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have hh := (CollapseFamily.mem_original a q).mp ha
  change 1+a=5 at eq
  omega

theorem original_real {q : Nat} (hq : 0 < q) : Realizable (originalSpectrum q) :=
  odd_spectrum_realizable (original_realizable hq)

theorem inserted_real {q : Nat} (hq : 2 ≤ q) : Realizable (insert 5 (originalSpectrum q)) :=
  enlarged_is_insert q ▸ odd_spectrum_realizable (enlarged_realizable hq)

theorem original_degree {q : Nat} (hq : 0 < q) :
    minimumDegree (originalSpectrum q) (original_real hq) =
      16*q*q + (if q%2=1 then 16*q else 0) + 11 :=
  (odd_minimum_degree (original_realizable hq)).trans (old_exact hq)

private theorem degree_congr {S T : Finset Nat} (eq : S = T)
    (hs : Realizable S) (ht : Realizable T) : minimumDegree S hs = minimumDegree T ht := by
  cases eq; rfl

private theorem inserted_cost {q : Nat} (hq : 2 ≤ q) :
    minimumDegree _ (inserted_real hq) = minimum _ (enlarged_realizable hq) :=
  (degree_congr (enlarged_is_insert q).symm _ _).trans (odd_minimum_degree (enlarged_realizable hq))

theorem inserted_degree_bounds {q : Nat} (hq : 2 ≤ q) :
    32*q+1 ≤ minimumDegree (insert 5 (originalSpectrum q)) (inserted_real hq) ∧
    minimumDegree (insert 5 (originalSpectrum q)) (inserted_real hq) ≤ 64*q+3 := by
  rw [inserted_cost hq]
  exact ⟨new_lower hq,new_upper hq⟩

/-- For every integer factor K, adding the single actual fiber cardinality
five reduces the least realizing degree by at least that factor for q ≥ 5K. -/
theorem relative_degree_collapse {K q : Nat} (hq : 2 ≤ q) (large : 5*K ≤ q) :
    K * minimumDegree (insert 5 (originalSpectrum q)) (inserted_real hq) ≤
      minimumDegree (originalSpectrum q) (original_real (by omega)) := by
  change _ ≤ minimumDegree (actualOddLabels _) _
  rw [inserted_cost hq,odd_minimum_degree (original_realizable (by omega : 0 < q))]
  exact relative_collapse hq large

/-- The quotient of least realizing degrees, parametrized by q = n+2 so
both spectra are in their proved domains for every index. -/
def degreeRatio (n : Nat) : ℝ :=
  (minimumDegree _ (inserted_real (by omega : 2 ≤ n+2)) : ℝ) /
    minimumDegree _ (original_real (by omega : 0 < n+2))

private theorem ratio_lt {new old K : Nat} {ε : ℝ} (positive : 0 < ε)
    (hK : 1/ε < K) (oldpos : 0 < old) (bn : K*new ≤ old) : |(new:ℝ)/old| < ε := by
  have kpos : (0:ℝ) < K := (div_pos one_pos positive).trans hK
  have oldreal : (0:ℝ) < old := by exact_mod_cast oldpos
  have bound : (K:ℝ)*new ≤ old := by exact_mod_cast bn
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) oldreal.le)]
  have compare : (new:ℝ)/old ≤ 1/(K:ℝ) := (div_le_div_iff₀ oldreal kpos).mpr (by
    rw [one_mul,mul_comm]; exact bound)
  exact compare.trans_lt ((div_lt_iff₀ kpos).mpr (((div_lt_iff₀ positive).mp hK).trans_eq (mul_comm _ _)))

theorem degreeRatio_tendsto_zero : Filter.Tendsto degreeRatio Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε positive
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  refine ⟨5*K,?_⟩
  intro n hn
  let old := minimumDegree _ (original_real (by omega : 0 < n+2))
  let new := minimumDegree _ (inserted_real (by omega : 2 ≤ n+2))
  have oldpos : 0 < old := by
    change 0 < minimumDegree _ (original_real (by omega : 0 < n+2))
    rw [original_degree (by omega : 0 < n+2)]
    omega
  have bn : K*new ≤ old := relative_degree_collapse (by omega : 2 ≤ n+2) (by omega)
  rw [Real.dist_eq,sub_zero]
  exact ratio_lt positive hK oldpos bn

private theorem polynomial_from_support (even : Bool) (ks labels : List Nat)
    (adm : if even then EvenAdmissible ks else OddAdmissible ks)
    (supp : ∀ n, n ∈ emissions (if even then 0 else 1) 0 ks ↔ n ∈ labels) :
    ∃ p : RealPolynomial, p.val.natDegree = 1+length 0 ks ∧ spectrum p = labels.toFinset := by
  obtain ⟨p,deg,spec⟩ := walk_to_polynomial even ks adm
  exact ⟨p,deg,spec.trans (Finset.ext (fun n =>
    List.mem_toFinset.trans ((supp n).trans List.mem_toFinset.symm)))⟩

/-- The Section 5 parity lift raises the actual minimum realizing degree by
exactly one for every realizable odd spectrum. -/
theorem polynomial_parity_lift (S : List Nat) (hs : Realizable S.toFinset)
    (positive : ∀ n ∈ S, 0 < n) :
    ∃ he : Realizable (liftLabels S).toFinset,
      minimumDegree _ he = minimumDegree _ hs + 1 := by
  have hz : 0 ∉ S := fun h => (Nat.lt_irrefl 0) (positive 0 h)
  have ez : 0 ∈ liftLabels S := by simp [liftLabels]
  obtain ⟨ks,ko,ksupp,kcost⟩ := PolynomialSweep.minimumDegree_walk hs
  simp only [if_neg hz,List.mem_toFinset] at ko ksupp
  have ok : HasOddLength S (length 0 ks) := ⟨ks,ko,rfl,ksupp⟩
  obtain ⟨ls,la,ll,lsupp⟩ :=
    (parity_lift S positive (1+length 0 ks)).mpr ⟨_,ok,rfl⟩
  obtain ⟨p,deg,spec⟩ := polynomial_from_support true ls (liftLabels S) la lsupp
  let he : Realizable _ := ⟨p,spec⟩
  have eupper := minimumDegree_le he p spec
  obtain ⟨best,ba,bsupp,bcost⟩ := PolynomialSweep.minimumDegree_walk he
  simp only [if_pos ez,List.mem_toFinset] at ba bsupp
  obtain ⟨k,⟨os,oa,ol,osupp⟩,diff⟩ :=
    (parity_lift S positive (length 0 best)).mp ⟨best,ba,rfl,bsupp⟩
  obtain ⟨q,qd,qs⟩ := polynomial_from_support false os S oa osupp
  have oupper := minimumDegree_le hs q qs
  exact ⟨he,by omega⟩

theorem fixed_witness_degrees :
    (∃ h : Realizable ExtremalWitnesses.oddCounts.toFinset, minimumDegree _ h = 103) ∧
    (∃ h : Realizable ExtremalWitnesses.evenCounts.toFinset, minimumDegree _ h = 108) := by
  constructor
  · obtain ⟨adm,supp,cost⟩ := ExtremalWitnesses.odd_witness
    obtain ⟨p,deg,hs⟩ := polynomial_from_support false _ _ adm supp
    let h : Realizable _ := ⟨p,hs⟩
    obtain ⟨r,hr,hd⟩ := minimumDegree_attained h
    exact ⟨h,Nat.le_antisymm ((minimumDegree_le h p hs).trans_eq (deg.trans cost))
      ((degree_lower_odd_witness r hr).trans_eq hd)⟩
  · obtain ⟨adm,supp,cost⟩ := ExtremalWitnesses.even_witness
    obtain ⟨p,deg,hs⟩ := polynomial_from_support true _ _ adm supp
    let h : Realizable _ := ⟨p,hs⟩
    obtain ⟨r,hr,hd⟩ := minimumDegree_attained h
    exact ⟨h,Nat.le_antisymm ((minimumDegree_le h p hs).trans_eq (deg.trans cost))
      ((degree_lower_even_witness r hr).trans_eq hd)⟩

/-- Consequences for the capped extremal function. The upper bounds require
covering every realizable support in each cap. -/
theorem witness_cap_lower_bounds : 103 ≤ extremalDegree 25 ∧ 108 ≤ extremalDegree 26 := by
  obtain ⟨⟨ho,odd⟩,⟨he,even⟩⟩ := fixed_witness_degrees
  exact ⟨odd ▸ minimumDegree_le_extremalDegree ho (by decide),
    even ▸ minimumDegree_le_extremalDegree he (by decide)⟩

def entrySpectrum (q : Nat) : Finset Nat := insert 0 (insert 6 ((original q).map (2+·)).toFinset)

/-- The actual even entry spectrum has a realizing polynomial at the stated
linear degree, and its largest explicit fiber forces the other inequality. -/
theorem entry_degree_bounds {q : Nat} (hq : 2 ≤ q) :
    ∃ h : Realizable (entrySpectrum q),
      32*q+2 ≤ minimumDegree _ h ∧ minimumDegree _ h ≤ 64*q+14 := by
  obtain ⟨ks,adm,cost,supp⟩ := CollapseFamily.even_entry_tour q hq
  obtain ⟨p,degree,spectrum⟩ := walk_to_polynomial true ks adm
  have spec : PolynomialFibers.spectrum p = entrySpectrum q := by
    rw [spectrum]
    ext n
    simpa only [entrySpectrum,List.mem_toFinset,Finset.mem_insert] using supp n
  let h : Realizable _ := ⟨p,spec⟩
  have mem : 32*q ∈ original q := (CollapseFamily.mem_original _ _).mpr (by omega)
  have label : 32*q+2 ∈ entrySpectrum q := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,mem,by omega⟩)
  exact ⟨h,label_le_minimumDegree h label,(minimumDegree_le h p spec).trans_eq (degree.trans cost)⟩

/-- A signed quadratic upper bound for the entry defect of the primitive
family at the fixed parameter five. -/
theorem negative_entry_defect {q : Nat} (hq : 9 ≤ q) :
    ∃ h : Realizable (entrySpectrum q),
      (minimumDegree _ h : ℤ) - minimumDegree _ (original_real (by omega : 0 < q)) - 1 ≤
        -8*(q:ℤ)^2 := by
  obtain ⟨h,_,upper⟩ := entry_degree_bounds (by omega : 2 ≤ q)
  refine ⟨h,?_⟩
  have low := old_lower (by omega : 0 < q)
  have spec := odd_minimum_degree (original_realizable (by omega : 0 < q))
  change minimumDegree (originalSpectrum q) _ = _ at spec
  have low' : 16*q*q+11 ≤ minimumDegree _ (original_real (by omega : 0 < q)) :=
    low.trans_eq spec.symm
  have L : 16*(q:ℤ)*q+11 ≤ (minimumDegree _ (original_real (by omega : 0 < q)) : ℤ) := by
    exact_mod_cast low'
  have U : (minimumDegree _ h : ℤ) ≤ 64*(q:ℤ)+14 := by exact_mod_cast upper
  have large : (9:ℤ) ≤ q := by exact_mod_cast hq
  nlinarith [mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ (q:ℤ) by positivity)]

/-- For all six plotted rows, the original degree minimum and the maximum
fiber count have their displayed values, and a polynomial of the displayed
post-insertion degree exists. -/
theorem figure_two_polynomial_rows {q f d u : Nat} (row : (q,f,d,u) ∈ panelC) :
    ∃ h : Realizable (originalSpectrum q), minimumDegree _ h = d ∧
      f ∈ insert 5 (originalSpectrum q) ∧ (∀ n ∈ insert 5 (originalSpectrum q), n ≤ f) ∧
      ∃ p : RealPolynomial, p.val.natDegree = u ∧ spectrum p = insert 5 (originalSpectrum q) := by
  obtain ⟨hq,old,largest,maximum,ks,adm,cost,supp⟩ := panelC_verified row
  obtain ⟨p,deg,spec⟩ := walk_to_polynomial false ks adm
  refine ⟨original_real hq,(odd_minimum_degree (original_realizable hq)).trans old,?_,?_,p,deg.trans cost,?_⟩
  · rw [← enlarged_is_insert]
    exact List.mem_toFinset.mpr largest
  · rw [← enlarged_is_insert]
    exact fun n hn => maximum n (List.mem_toFinset.mp hn)
  · rw [spec]
    ext n
    simpa only [originalSpectrum,actualOddLabels,Finset.mem_insert,List.mem_toFinset] using supp n

end
end HiddenDegree.PolynomialConsequences
