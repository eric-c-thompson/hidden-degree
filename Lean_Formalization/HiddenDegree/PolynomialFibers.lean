import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card

/-! Distinct real fibers, their range, and the two degree extrema of Section 1. -/

namespace HiddenDegree.PolynomialFibers

open Polynomial

noncomputable section

/-- Constants, including the zero polynomial, are excluded from the domain. -/
abbrev RealPolynomial := {p : Polynomial ℝ // 0 < p.degree}

/-- The actual finite set of real inputs at ordinate `y`. -/
def fiber (p : RealPolynomial) (y : ℝ) : Finset ℝ :=
  (p.val - C y).roots.toFinset

theorem mem_fiber (p : RealPolynomial) (x y : ℝ) :
    x ∈ fiber p y ↔ p.val.eval x = y := by
  simpa only [fiber, Multiset.mem_toFinset] using
    (mem_roots_sub_C (p := p.val) (a := y) (x := x) p.property)

theorem fiber_as_set (p : RealPolynomial) (y : ℝ) :
    (fiber p y : Set ℝ) = {x | p.val.eval x = y} := by
  ext x
  exact mem_fiber p x y

theorem fiber_finite (p : RealPolynomial) (y : ℝ) :
    {x | p.val.eval x = y}.Finite := by
  rw [← fiber_as_set]
  exact Finset.finite_toSet _

def fiberCount (p : RealPolynomial) (y : ℝ) : ℕ := (fiber p y).card

theorem fiberCount_eq_ncard (p : RealPolynomial) (y : ℝ) :
    fiberCount p y = {x | p.val.eval x = y}.ncard := by
  rw [← fiber_as_set]
  simp [fiberCount]

theorem fiberCount_le_degree (p : RealPolynomial) (y : ℝ) :
    fiberCount p y ≤ p.val.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots_sub_C' p.property)

/-- The range of `fiberCount`, represented as a finite set for capped maxima. -/
def spectrum (p : RealPolynomial) : Finset ℕ := by
  classical
  exact (Finset.range (p.val.natDegree + 1)).filter (fun n => ∃ y, fiberCount p y = n)

theorem mem_spectrum (p : RealPolynomial) (n : ℕ) :
    n ∈ spectrum p ↔ ∃ y, fiberCount p y = n := by
  classical
  rw [spectrum, Finset.mem_filter]
  constructor
  · exact And.right
  · rintro ⟨y, rfl⟩
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (fiberCount_le_degree p y)), y, rfl⟩

theorem spectrum_as_range (p : RealPolynomial) :
    (spectrum p : Set ℕ) = Set.range (fiberCount p) := by
  ext n
  exact mem_spectrum p n

theorem spectrum_nonempty (p : RealPolynomial) : (spectrum p).Nonempty :=
  ⟨_, (mem_spectrum p _).mpr ⟨0, rfl⟩⟩

def Realizable (S : Finset ℕ) : Prop := ∃ p : RealPolynomial, spectrum p = S

private theorem exists_degree {S : Finset ℕ} (h : Realizable S) :
    ∃ d, ∃ p : RealPolynomial, spectrum p = S ∧ p.val.natDegree = d := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, p, hp, rfl⟩

/-- The minimum exists on the manuscript's domain of realizable spectra. -/
def minimumDegree (S : Finset ℕ) (h : Realizable S) : ℕ := by
  classical
  exact Nat.find (exists_degree h)

theorem minimumDegree_attained {S : Finset ℕ} (h : Realizable S) :
    ∃ p : RealPolynomial, spectrum p = S ∧ p.val.natDegree = minimumDegree S h := by
  classical
  exact Nat.find_spec (exists_degree h)

theorem minimumDegree_le {S : Finset ℕ} (h : Realizable S) (p : RealPolynomial)
    (hp : spectrum p = S) : minimumDegree S h ≤ p.val.natDegree := by
  classical
  exact Nat.find_min' (exists_degree h) ⟨p, hp, rfl⟩

theorem label_le_minimumDegree {S : Finset ℕ} (h : Realizable S) {n : ℕ} (hn : n ∈ S) :
    n ≤ minimumDegree S h := by
  obtain ⟨p, rfl, hd⟩ := minimumDegree_attained h
  obtain ⟨y, rfl⟩ := (mem_spectrum p n).mp hn
  exact hd ▸ fiberCount_le_degree p y

/-- All realizable subsets of the inclusive cap. -/
def cappedSpectra (M : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range (M + 1)).powerset.filter Realizable

theorem mem_cappedSpectra (M : ℕ) (S : Finset ℕ) :
    S ∈ cappedSpectra M ↔ S ⊆ Finset.range (M + 1) ∧ Realizable S := by
  classical
  simp [cappedSpectra]

/-- `D(M)` takes a finite supremum. The empty family has supremum zero in ℕ. -/
def extremalDegree (M : ℕ) : ℕ :=
  (cappedSpectra M).attach.sup (fun S => minimumDegree S.1 ((mem_cappedSpectra M S.1).mp S.2).2)

theorem minimumDegree_le_extremalDegree {M : ℕ} {S : Finset ℕ} (h : Realizable S)
    (hcap : S ⊆ Finset.range (M + 1)) : minimumDegree S h ≤ extremalDegree M := by
  let s : {s // s ∈ cappedSpectra M} := ⟨S, (mem_cappedSpectra M S).mpr ⟨hcap, h⟩⟩
  exact Finset.le_sup (s := (cappedSpectra M).attach) (b := s)
    (f := fun t => minimumDegree t.1 ((mem_cappedSpectra M t.1).mp t.2).2) (Finset.mem_attach _ _)

theorem extremalDegree_le {M d : ℕ}
    (h : ∀ S (hs : Realizable S), S ⊆ Finset.range (M + 1) → minimumDegree S hs ≤ d) :
    extremalDegree M ≤ d := by
  apply Finset.sup_le
  intro s _
  exact h s.1 _ ((mem_cappedSpectra M s.1).mp s.2).1

/-- The zero-length odd walk's proposed spectrum is attained by the identity polynomial. -/
def identityPolynomial : RealPolynomial := ⟨X, by simp⟩

theorem identity_fiber (y : ℝ) : fiber identityPolynomial y = {y} := by
  ext x
  rw [mem_fiber, Finset.mem_singleton]
  simp [identityPolynomial]

theorem identity_spectrum : spectrum identityPolynomial = {1} := by
  ext n
  rw [mem_spectrum, Finset.mem_singleton]
  simp only [fiberCount, identity_fiber, Finset.card_singleton]
  simp [eq_comm]

theorem minimumDegree_singleton_one :
    minimumDegree {1} ⟨identityPolynomial, identity_spectrum⟩ = 1 := by
  apply le_antisymm
  · simpa [identityPolynomial] using
      minimumDegree_le ⟨identityPolynomial, identity_spectrum⟩ identityPolynomial identity_spectrum
  · exact label_le_minimumDegree _ (Finset.mem_singleton_self 1)

/-- At every positive cap the supremum is a maximum over a nonempty family. -/
theorem extremalDegree_attained {M : ℕ} (hM : 0 < M) :
    ∃ S ∈ cappedSpectra M, ∃ h : Realizable S, extremalDegree M = minimumDegree S h := by
  have h₁ : ({1} : Finset ℕ) ∈ cappedSpectra M := by
    apply (mem_cappedSpectra M {1}).mpr
    exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)),
      identityPolynomial, identity_spectrum⟩
  let s₁ : {s // s ∈ cappedSpectra M} := ⟨{1}, h₁⟩
  obtain ⟨s, _, heq⟩ := Finset.exists_mem_eq_sup (cappedSpectra M).attach
    ⟨s₁, Finset.mem_attach _ _⟩
    (fun S => minimumDegree S.1 ((mem_cappedSpectra M S.1).mp S.2).2)
  exact ⟨s.1, s.2, _, heq⟩

end

end HiddenDegree.PolynomialFibers
