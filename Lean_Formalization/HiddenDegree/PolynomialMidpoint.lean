import HiddenDegree.CriticalLevels
import Mathlib.Analysis.Polynomial.Basic

/-! The midpoint rule for distinct real preimages. The proof cuts a bounded
interval at the roots of the derivative, accounts for each common endpoint,
then places the interval endpoints beyond the three polynomial fibers. -/

namespace HiddenDegree.CriticalLevels
open PolynomialFibers Set Filter
noncomputable section

def OutsideOrCenter (l c r z : ℝ) : Prop := z < l ∨ z = c ∨ r < z

private def branchCount (a b y : ℝ) : Nat :=
  if (a < y ∧ y < b) ∨ (b < y ∧ y < a) then 1 else 0

private theorem branch_balance {l c r a b : ℝ} (hl : l<c) (hr : c<r) (hne : a≠b)
    (ha : OutsideOrCenter l c r a) (hb : OutsideOrCenter l c r b) :
    branchCount a b l + branchCount a b r =
      2*branchCount a b c + (if a=c then 1 else 0) + (if b=c then 1 else 0) := by
  rcases ha with h | h | h <;> rcases hb with k | k | k <;>
    unfold branchCount <;> split_ifs <;> first | rfl | omega | grind

private def interiorCritical (p : RealPolynomial) (u v : ℝ) : Finset ℝ :=
  p.val.derivative.roots.toFinset.filter (fun x => u<x ∧ x<v)

private theorem mem_interiorCritical {p : RealPolynomial} {u v x : ℝ} :
    x ∈ interiorCritical p u v ↔ p.val.derivative.eval x = 0 ∧ u<x ∧ x<v := by
  have nz : p.val.derivative ≠ 0 := by
    intro h
    have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h
    have := Polynomial.natDegree_pos_iff_degree_pos.mpr p.property
    omega
  simp [interiorCritical, Polynomial.mem_roots nz, Polynomial.IsRoot]

/-- Cut a finite interval at the interior roots of the derivative. A property
that holds on monotone branches and glues at each such cut holds on the interval. -/
theorem induction_on_branches (p : RealPolynomial) {P : ℝ → ℝ → Prop}
    (base : ∀ u v, u < v →
      (StrictMonoOn p.val.eval (Icc u v) ∨ StrictAntiOn p.val.eval (Icc u v)) → P u v)
    (join : ∀ u x v, u < x → x < v → p.val.derivative.eval x = 0 →
      P u x → P x v → P u v) {u v : ℝ} (hv : u < v) : P u v := by
  classical
  generalize he : (interiorCritical p u v).card = n
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    by_cases nonempty : (interiorCritical p u v).Nonempty
    · obtain ⟨x,hx⟩ := nonempty
      obtain ⟨hd,hux,hxv⟩ := mem_interiorCritical.mp hx
      have small (a b : ℝ) (ha : u ≤ a) (hb : b ≤ v) (out : x ∉ interiorCritical p a b) :
          (interiorCritical p a b).card < n := by
        rw [← he]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun e => out (e.symm ▸ hx)⟩
        intro t ht
        obtain ⟨hz,hat,htb⟩ := mem_interiorCritical.mp ht
        exact mem_interiorCritical.mpr ⟨hz,lt_of_le_of_lt ha hat,lt_of_lt_of_le htb hb⟩
      have leftlt := small u x le_rfl hxv.le (by simp [mem_interiorCritical])
      have rightlt := small x v hux.le le_rfl (by simp [mem_interiorCritical])
      exact join u x v hux hxv hd (ih _ leftlt hux rfl) (ih _ rightlt hxv rfl)
    · have mono := monotone_branch p u v (by
        intro x hx hzero
        exact nonempty ⟨x,mem_interiorCritical.mpr ⟨hzero,hx⟩⟩)
      exact base u v hv mono

/-- The endpoint corrections count half-branches at the central ordinate.
They cancel in pairs when the interval is cut at a critical point. -/
theorem open_midpoint (p : RealPolynomial) {l c r u v : ℝ} (hl : l<c) (hr : c<r)
    (hv : u<v) (huval : OutsideOrCenter l c r (p.val.eval u))
    (hvval : OutsideOrCenter l c r (p.val.eval v))
    (hcrit : ∀ x, p.val.derivative.eval x = 0 → OutsideOrCenter l c r (p.val.eval x)) :
    (openFiber p u v l).card + (openFiber p u v r).card =
      2*(openFiber p u v c).card + (if p.val.eval u=c then 1 else 0) +
        (if p.val.eval v=c then 1 else 0) := by
  revert huval hvval
  refine induction_on_branches p (P := fun u v =>
    OutsideOrCenter l c r (p.val.eval u) → OutsideOrCenter l c r (p.val.eval v) →
    (openFiber p u v l).card + (openFiber p u v r).card =
    2*(openFiber p u v c).card + (if p.val.eval u=c then 1 else 0) +
    (if p.val.eval v=c then 1 else 0)) ?_ ?_ hv
  · intro u v hv mono huval hvval
    have ne : p.val.eval u ≠ p.val.eval v := by
      rcases mono with inc | dec
      · exact (inc (Set.left_mem_Icc.mpr hv.le) (Set.right_mem_Icc.mpr hv.le) hv).ne
      · exact (dec (Set.left_mem_Icc.mpr hv.le) (Set.right_mem_Icc.mpr hv.le) hv).ne'
    simp only [count_on_branch p hv mono]
    exact branch_balance hl hr ne huval hvval
  · intro u x v hux hxv hd left right huval hvval
    have sx := hcrit x hd
    have L := left huval sx
    have R := right sx hvval
    simp only [openFiber_split p hux hxv]
    have el : p.val.eval x ≠ l := by rcases sx with h | h | h <;> linarith
    have er : p.val.eval x ≠ r := by rcases sx with h | h | h <;> linarith
    simp only [if_neg el, if_neg er]
    omega

/-- A common bounded interval contains the complete fibers at all three
ordinates. Its two endpoint values lie outside the closed range of interest. -/
theorem enclosing_interval (p : RealPolynomial) (l c r : ℝ) :
    ∃ B : ℝ, 0 < B ∧
      (p.val.eval (-B) < l ∨ r < p.val.eval (-B)) ∧ (p.val.eval B < l ∨ r < p.val.eval B) ∧
      ∀ y : ℝ, y = l ∨ y = c ∨ y = r → openFiber p (-B) B y = fiber p y := by
  classical
  let allPts := fiber p l ∪ fiber p c ∪ fiber p r
  obtain ⟨U,hu⟩ := ((allPts.image abs).finite_toSet).bddAbove
  let q := p.val.comp (-Polynomial.X)
  have hq : 0 < q.degree := by
    apply Polynomial.natDegree_pos_iff_degree_pos.mp
    simpa [q, Polynomial.natDegree_comp] using Polynomial.natDegree_pos_iff_degree_pos.mpr p.property
  let K := max (-l) r
  obtain ⟨B,hB,hp,hm⟩ := ((Filter.eventually_gt_atTop (max U 0)).and
    (((p.val.abs_tendsto_atTop p.property).eventually_gt_atTop K).and
      ((q.abs_tendsto_atTop hq).eventually_gt_atTop K))).exists
  have small (y : ℝ) (hy : y=l ∨ y=c ∨ y=r) : openFiber p (-B) B y = fiber p y := by
    ext x
    constructor
    · exact fun hx => (Finset.mem_filter.mp hx).1
    · intro hx
      have mem : x ∈ allPts := by rcases hy with rfl | rfl | rfl <;> simp [allPts,hx]
      have bound : |x| ≤ U := hu (Finset.mem_image.mpr ⟨_,mem,rfl⟩)
      have ltB := lt_of_le_of_lt bound (lt_of_le_of_lt (le_max_left _ _) hB)
      exact Finset.mem_filter.mpr ⟨hx,abs_lt.mp ltB⟩
  have far {z : ℝ} (hz : K < |z|) : z<l ∨ r<z := by
    have a : -l < |z| := lt_of_le_of_lt (le_max_left _ _) hz
    have b : r < |z| := lt_of_le_of_lt (le_max_right _ _) hz
    rcases le_total 0 z with h | h
    · exact Or.inr (by simpa [abs_of_nonneg h] using b)
    · rw [abs_of_nonpos h] at a; exact Or.inl (by linarith)
  have minus : K < |p.val.eval (-B)| := by simpa [q, Polynomial.eval_comp] using hm
  exact ⟨B, lt_of_le_of_lt (le_max_right _ _) hB, far minus, far hp, small⟩

/-- At a level isolated from the other critical values, the two neighboring
fiber cardinalities add to twice the critical fiber cardinality. This also
covers nonturning stationary points and simultaneous multiple extrema. -/
theorem polynomial_midpoint (p : RealPolynomial) {l c r : ℝ} (hl : l<c) (hr : c<r)
    (hcrit : ∀ x, p.val.derivative.eval x = 0 → OutsideOrCenter l c r (p.val.eval x)) :
    fiberCount p l + fiberCount p r = 2*fiberCount p c := by
  obtain ⟨B,hbpos,ends,ends',small⟩ := enclosing_interval p l c r
  have classify {z : ℝ} (hz : z<l ∨ r<z) : OutsideOrCenter l c r z :=
    hz.elim Or.inl (fun h => Or.inr (Or.inr h))
  have H := open_midpoint p hl hr (show -B<B by linarith) (classify ends) (classify ends') hcrit
  have ne {z : ℝ} (hz : z<l ∨ r<z) : z ≠ c := by rcases hz with h | h <;> linarith
  simpa [small l (Or.inl rfl), small c (Or.inr (Or.inl rfl)), small r (Or.inr (Or.inr rfl)),
    ne ends, ne ends', fiberCount] using H


private theorem separates (s : Finset ℝ) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ s, z = c ∨ δ ≤ |z - c| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases he : a = c
    · refine ⟨δ, hδ, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Or.inl he
      · exact h z hz
    · refine ⟨min δ |a - c|, lt_min hδ (abs_pos.mpr (sub_ne_zero.mpr he)), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Or.inr (min_le_right _ _)
      · exact (h z hz).imp_right (le_trans (min_le_left _ _))

theorem isolated_critical_values (p : RealPolynomial) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, p.val.derivative.eval x = 0 →
      p.val.eval x = c ∨ δ ≤ |p.val.eval x - c| := by
  classical
  let crit := p.val.derivative.roots.toFinset
  obtain ⟨δ,hδ,hsep⟩ := separates (crit.image p.val.eval) c
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have hn : p.val.derivative ≠ 0 := by
    intro hz
    exact (Nat.ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mpr p.property))
      (Polynomial.natDegree_eq_zero_of_derivative_eq_zero hz)
  have hx' : x ∈ crit := by
    simpa [crit,Polynomial.mem_roots hn,Polynomial.IsRoot] using hx
  exact hsep _ (Finset.mem_image.mpr ⟨x,hx',rfl⟩)

/-- Every level has one positive radius for every choice of a lower and an upper ordinate. -/
theorem local_polynomial_midpoint (p : RealPolynomial) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Ioo (c - δ) c, ∀ r ∈ Ioo c (c + δ),
      fiberCount p l + fiberCount p r = 2 * fiberCount p c := by
  obtain ⟨δ,hδ,iso⟩ := isolated_critical_values p c
  refine ⟨δ,hδ,?_⟩
  intro l hl r hr
  apply polynomial_midpoint p hl.2 hr.1
  intro x hx
  rcases iso x hx with eq | sep
  · exact Or.inr (Or.inl eq)
  · rcases le_or_gt (p.val.eval x) c with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep
      exact Or.inl (by linarith [hl.1])
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at sep
      exact Or.inr (Or.inr (by linarith [hr.2]))

/-- The greatest attained fiber size occurs throughout an open interval of regular values. -/
theorem maximum_on_regular_interval (p : RealPolynomial) :
    ∃ u v : ℝ, u < v ∧ ∀ y ∈ Ioo u v,
      (∀ x, p.val.eval x = y → p.val.derivative.eval x ≠ 0) ∧
      fiberCount p y = (spectrum p).max' (spectrum_nonempty p) := by
  let M := (spectrum p).max' (spectrum_nonempty p)
  obtain ⟨c,hc⟩ : ∃ c, fiberCount p c = M :=
    (mem_spectrum p M).mp (Finset.max'_mem _ _)
  have bound (y : ℝ) : fiberCount p y ≤ M :=
    Finset.le_max' _ _ ((mem_spectrum p _).mpr ⟨y,rfl⟩)
  obtain ⟨δ,hδ,mid⟩ := local_polynomial_midpoint p c
  obtain ⟨η,hη,sep⟩ := isolated_critical_values p c
  refine ⟨c,c + min δ η, by linarith [lt_min hδ hη],?_⟩
  intro y hy
  have hm : c - δ/2 ∈ Ioo (c-δ) c := ⟨by linarith,by linarith⟩
  have hy' : y ∈ Ioo c (c+δ) :=
    ⟨hy.1, by linarith [hy.2,min_le_left δ η]⟩
  constructor
  · intro x hxy hz
    rcases sep x hz with heq | hsep
    · linarith [hy.1]
    · rw [hxy,abs_of_nonneg (sub_nonneg.mpr hy.1.le)] at hsep
      linarith [hy.2, min_le_right δ η]
  · have h := mid _ hm _ hy'
    have := bound (c-δ/2)
    have := bound y
    change fiberCount p y = M
    omega

/-- Bisection of a regular interval with distinct endpoint counts would
give an interval with unequal counts of smaller sum. -/
theorem regular_interval_constant (p : RealPolynomial) {u v : ℝ} (huv : u < v)
    (hfree : ∀ x, p.val.derivative.eval x = 0 → p.val.eval x < u ∨ v < p.val.eval x) :
    fiberCount p u = fiberCount p v := by
  generalize hn : fiberCount p u + fiberCount p v = n
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    let m := (u + v) / 2
    have hum : u < m := by dsimp [m]; linarith
    have hmv : m < v := by dsimp [m]; linarith
    have bal := polynomial_midpoint p hum hmv (fun x hx =>
      (hfree x hx).elim Or.inl (fun h => Or.inr (Or.inr h)))
    rcases lt_trichotomy (fiberCount p u) (fiberCount p v) with h | h | h
    · have eq := ih _ (show fiberCount p u + fiberCount p m < n by omega) (u := u) (v := m) hum (fun x hx =>
        (hfree x hx).imp_right (lt_trans hmv)) rfl
      omega
    · exact h
    · have eq := ih _ (show fiberCount p m + fiberCount p v < n by omega) (u := m) (v := v) hmv (fun x hx =>
        (hfree x hx).imp_left (fun h => lt_trans h hum)) rfl
      omega


end
end HiddenDegree.CriticalLevels
