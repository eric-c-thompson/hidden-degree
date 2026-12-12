import HiddenDegree.PolynomialTails
import HiddenDegree.CriticalJumps
import Mathlib.Data.Finset.Max

/-! The forward direction of Proposition 2.1. Sweep the output axis from
left to right through the distinct critical values of the normalized polynomial. -/
namespace HiddenDegree.PolynomialSweep
open PolynomialFibers CriticalLevels Walk Set Filter Polynomial
noncomputable section

private theorem regular_before (p : RealPolynomial) {a c t : ℝ}
    (iso : ∀ x, p.val.derivative.eval x = 0 → OutsideOrCenter a c t (p.val.eval x))
    (ct : c < t) {y : ℝ} (ay : a ≤ y) (yc : y < c) : fiberCount p a = fiberCount p y := by
  rcases eq_or_lt_of_le ay with rfl | h
  · rfl
  apply regular_interval_constant p h
  intro x hx
  rcases iso x hx with h | h | h
  · exact Or.inl h
  · exact Or.inr (h.symm ▸ yc)
  · exact Or.inr (yc.trans (ct.trans h))

private theorem regular_after (p : RealPolynomial) {a c t : ℝ}
    (iso : ∀ x, p.val.derivative.eval x = 0 → OutsideOrCenter a c t (p.val.eval x))
    (ac : a < c) {y : ℝ} (cy : c < y) (yt : y ≤ t) : fiberCount p y = fiberCount p t := by
  rcases eq_or_lt_of_le yt with rfl | h
  · rfl
  apply regular_interval_constant p h
  intro x hx
  rcases iso x hx with h | h | h
  · exact Or.inl (h.trans (ac.trans cy))
  · exact Or.inl (h.symm ▸ cy)
  · exact Or.inr h

private theorem sweep_band (p : RealPolynomial) (ε : Nat) (he : ε ≤ 1) (S : Finset ℝ) :
    ∀ (a b : ℝ) (h : Nat), a < b → fiberCount p a = ε + 2*h →
    (∀ c ∈ S, c ∈ Ioo a b) →
    (∀ x, p.val.derivative.eval x = 0 → p.val.eval x < a ∨ p.val.eval x ∈ S ∨ b < p.val.eval x) →
    (ε = 0 → ∀ c ∈ S, ∀ y, c < y → 2 ≤ fiberCount p y) →
    ∃ ks, (∀ n, n ∈ emissions ε h ks ↔ ∃ y ∈ Icc a b, fiberCount p y = n) ∧
      fiberCount p b = ε + 2*endpoint h ks ∧
      (∀ j ∈ ks, ε = 0 → 0 < j) ∧ length h ks ≤ ∑ c ∈ S, (criticalPreimages p c).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a b h ab initial ranges cover positive
    by_cases hn : S.Nonempty
    · let c := S.min' hn
      have hc : c ∈ S := Finset.min'_mem _ _
      obtain ⟨ac,cb⟩ := ranges c hc
      let rest := S.erase c
      let candidates := insert b rest
      have hbc : b ∈ candidates := Finset.mem_insert_self _ _
      let d := candidates.min' ⟨b,hbc⟩
      have cd : c < d := by
        have hd : d ∈ candidates := Finset.min'_mem _ _
        rcases Finset.mem_insert.mp hd with e | hd
        · exact e ▸ cb
        · have hd' := Finset.mem_erase.mp hd
          exact lt_of_le_of_ne (S.min'_le _ hd'.2) (Ne.symm hd'.1)
      have db : d ≤ b := candidates.min'_le _ hbc
      let t := (c+d)/2
      have ct : c < t := by dsimp [t]; linarith
      have td : t < d := by dsimp [t]; linarith
      have tb : t < b := lt_of_lt_of_le td db
      have next_lt {z : ℝ} (hz : z ∈ rest) : t < z :=
        lt_of_lt_of_le td (candidates.min'_le z (Finset.mem_insert_of_mem hz))
      have iso : ∀ x, p.val.derivative.eval x = 0 → OutsideOrCenter a c t (p.val.eval x) := by
        intro x hx
        rcases cover x hx with lo | mem | hi
        · exact Or.inl lo
        · by_cases eq : p.val.eval x = c
          · exact Or.inr (Or.inl eq)
          · exact Or.inr (Or.inr (next_lt (Finset.mem_erase.mpr ⟨eq,mem⟩)))
        · exact Or.inr (Or.inr (tb.trans hi))
      let k := fiberCount p t / 2
      have mid := polynomial_midpoint p ac ct iso
      have nk : fiberCount p t = ε+2*k := by dsimp [k]; omega
      have event : fiberCount p c = ε+h+k := by omega
      have charge := polynomial_jump_bound p ac ct iso
      have step : distance h k ≤ (criticalPreimages p c).card := by
        rw [initial,nk] at charge
        unfold distance at charge ⊢
        omega
      obtain ⟨ks,support,endcount,pos,len⟩ := ih rest (Finset.erase_ssubset hc) t b k tb nk
        (fun z hz => ⟨next_lt hz,(ranges z (Finset.mem_erase.mp hz).2).2⟩) (by
          intro x hx
          rcases cover x hx with lo | mem | hi
          · exact Or.inl (lo.trans (ac.trans ct))
          · by_cases eq : p.val.eval x = c
            · exact Or.inl (eq.symm ▸ ct)
            · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨eq,mem⟩))
          · exact Or.inr (Or.inr hi)) (fun zero z hz => positive zero z (Finset.mem_erase.mp hz).2)
      refine ⟨k::ks,?_,endcount,?_,?_⟩
      · intro n
        simp only [emissions,List.mem_cons]
        constructor
        · rintro (rfl | rfl | mem)
          · exact ⟨a,⟨le_rfl,ab.le⟩,initial⟩
          · exact ⟨c,⟨ac.le,cb.le⟩,event⟩
          · obtain ⟨y,hy,eq⟩ := (support n).mp mem
            exact ⟨y,⟨(ac.trans ct).le.trans hy.1,hy.2⟩,eq⟩
        · rintro ⟨y,hy,rfl⟩
          rcases lt_trichotomy y c with yc | rfl | cy
          · exact Or.inl ((regular_before p iso ct hy.1 yc).symm.trans initial)
          · exact Or.inr (Or.inl event)
          · apply Or.inr ∘ Or.inr
            apply (support _).mpr
            rcases le_total t y with ty | yt
            · exact ⟨y,⟨ty,hy.2⟩,rfl⟩
            · exact ⟨t,⟨le_rfl,tb.le⟩,(regular_after p iso ac cy yt).symm⟩
      · intro j hj zero
        rcases List.mem_cons.mp hj with rfl | hj
        · have := positive zero c hc t ct
          omega
        · exact pos j hj zero
      · have sum := Finset.add_sum_erase S (fun z => (criticalPreimages p z).card) hc
        change distance h k + length k ks ≤ _
        change length k ks ≤ ∑ z ∈ S.erase c, (criticalPreimages p z).card at len
        exact (Nat.add_le_add step len).trans_eq sum
    · have empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have same {y : ℝ} (hy : y ∈ Icc a b) : fiberCount p a = fiberCount p y := by
        rcases eq_or_lt_of_le hy.1 with eq | ay
        · exact congrArg (fiberCount p) eq
        apply regular_interval_constant p ay
        intro x hx
        rcases cover x hx with lo | mem | hi
        · exact Or.inl lo
        · simp [empty] at mem
        · exact Or.inr (lt_of_le_of_lt hy.2 hi)
      refine ⟨[],?_,(same ⟨ab.le,le_rfl⟩).symm.trans initial,by simp,by simp [length]⟩
      intro n
      simp only [emissions,List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨a,⟨le_rfl,ab.le⟩,initial⟩
      · rintro ⟨y,hy,rfl⟩
        exact (same hy).symm.trans initial


/-- Every nonconstant polynomial yields a walk of its degree parity. Its
emitted set is exactly the spectrum and the polynomial degree pays for
one plus the full length of the walk. -/
theorem polynomial_to_walk (p : RealPolynomial) :
    ∃ ks : List Nat,
      (if Even p.val.natDegree then EvenAdmissible ks else OddAdmissible ks) ∧
      (∀ n, n ∈ emissions (if Even p.val.natDegree then 0 else 1) 0 ks ↔ n ∈ spectrum p) ∧
      1 + length 0 ks ≤ p.val.natDegree := by
  classical
  obtain ⟨g,_,spectrum_eq,degree_eq,coeff,upper,lower⟩ := normalized_tail_counts p
  let ε : Nat := if Even p.val.natDegree then 0 else 1
  let S := g.val.derivative.roots.toFinset.image g.val.eval
  have critical (x : ℝ) (hx : g.val.derivative.eval x = 0) : g.val.eval x ∈ S := by
    have point := (mem_criticalPreimages (p := g) (c := g.val.eval x) (x := x)).mpr ⟨hx,rfl⟩
    exact Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp point).1,rfl⟩
  obtain ⟨L,hL⟩ := S.finite_toSet.bddBelow
  obtain ⟨U,hU⟩ := S.finite_toSet.bddAbove
  obtain ⟨a,ha,first⟩ := ((eventually_lt_atBot L).and lower).exists
  obtain ⟨b,hb,last⟩ := ((eventually_gt_atTop (max a U)).and upper).exists
  have ab : a < b := lt_of_le_of_lt (le_max_left _ _) hb
  have bounds (z : ℝ) (hz : z ∈ S) : z ∈ Ioo a b :=
    ⟨ha.trans_le (hL hz), (hU hz).trans_lt (lt_of_le_of_lt (le_max_right _ _) hb)⟩
  have positive (zero : ε = 0) : ∀ c ∈ S, ∀ y : ℝ, c < y → 2 ≤ fiberCount g y := by
    have even : Even g.val.natDegree := by
      rw [degree_eq]
      by_contra h
      simp [ε,h] at zero
    obtain ⟨m,_,minimum,above⟩ := even_upward_fiber_lower g even coeff
    intro c hc y cy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hc
    exact above y ((minimum x).trans_lt cy)
  have eps : ε ≤ 1 := by unfold ε; split <;> decide
  obtain ⟨ks,support,atEnd,pos,cost⟩ := sweep_band g ε eps S a b 0 ab
    (by simpa only [Nat.mul_zero,Nat.add_zero] using first) bounds
    (fun x hx => Or.inr (Or.inl (critical x hx))) positive
  refine ⟨ks,?_,?_,?_⟩
  · by_cases even : Even p.val.natDegree
    · rw [if_pos even]
      simp only [ε,if_pos even] at last atEnd
      exact ⟨by omega,fun j hj => pos j hj (by simp [ε,even])⟩
    · rw [if_neg even]
      simp only [ε,if_neg even] at last atEnd
      unfold OddAdmissible
      omega
  · intro n
    change n ∈ emissions ε 0 ks ↔ n ∈ spectrum p
    rw [support,← spectrum_eq,mem_spectrum]
    constructor
    · rintro ⟨y,_,hy⟩
      exact ⟨y,hy⟩
    · rintro ⟨y,rfl⟩
      by_cases ya : y < a
      · have eq := regular_interval_constant g ya (fun x hx => Or.inr (bounds _ (critical x hx)).1)
        exact ⟨a,⟨le_rfl,ab.le⟩,eq.symm⟩
      by_cases by' : b < y
      · have eq := regular_interval_constant g by' (fun x hx => Or.inl (bounds _ (critical x hx)).2)
        exact ⟨b,⟨ab.le,le_rfl⟩,eq⟩
      exact ⟨y,⟨le_of_not_gt ya,le_of_not_gt by'⟩,rfl⟩
  · have mass := total_critical_mass_le g S
    have degpos := natDegree_pos_iff_degree_pos.mpr p.property
    omega

/-- Apply the forward sweep to an actual minimum-degree realizing polynomial. -/
theorem minimumDegree_walk {S : Finset Nat} (h : Realizable S) :
    ∃ ks : List Nat, (if 0 ∈ S then EvenAdmissible ks else OddAdmissible ks) ∧
      (∀ n, n ∈ emissions (if 0 ∈ S then 0 else 1) 0 ks ↔ n ∈ S) ∧
      1 + length 0 ks ≤ minimumDegree S h := by
  obtain ⟨p,hs,hd⟩ := minimumDegree_attained h
  have parity : 0 ∈ S ↔ Even p.val.natDegree := hs ▸ zero_mem_spectrum_iff_even_degree p
  obtain ⟨ks,adm,labels,cost⟩ := polynomial_to_walk p
  simp only [parity]
  exact ⟨ks,adm,fun n => (labels n).trans (by rw [hs]),cost.trans_eq hd⟩

end
end HiddenDegree.PolynomialSweep
