import HiddenDegree.Walk

/-! A finite set of obligations gives a uniform lower bound for arbitrary
walk lengths if each obligation is paid at a transition and distinct
obligations cannot be charged to the same transition. -/

namespace HiddenDegree.Walk

/-- One tag per directed transition. -/
def tags (tag : Nat → Nat → Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | h, k :: ks => tag h k :: tags tag k ks

def steps : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | h, k :: ks => (h,k) :: steps k ks

theorem step_data {x y : Nat} (h : Nat) (ks : List Nat)
    (he : (x,y) ∈ steps h ks) :
    x ∈ h :: ks ∧ y ∈ h :: ks ∧ x + y ∈ emissions 0 h ks := by
  induction ks generalizing h with
  | nil => simp [steps] at he
  | cons j js ih =>
    rcases List.mem_cons.mp he with eq | he
    · cases eq
      simp [emissions]
    · obtain ⟨hx,hy,ha⟩ := ih j he
      exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy,
        by simp [emissions, ha]⟩

theorem tags_of_emission {a : Nat} {tag : Nat → Nat → Nat} (h : Nat) (ks : List Nat)
    (he : a ∈ emissions 0 h ks)
    (hv : ∀ x ∈ h :: ks, 2 * x ≠ a)
    (ht : ∀ x ∈ h :: ks, ∀ y ∈ h :: ks, x + y = a → tag x y = a) :
    a ∈ tags tag h ks := by
  induction ks generalizing h with
  | nil =>
    have e : a = 2 * h := by simpa [emissions] using he
    exact False.elim (hv h (by simp) e.symm)
  | cons k ks ih =>
    simp only [emissions, List.mem_cons, Nat.zero_add] at he
    rcases he with e | e | he
    · exact False.elim (hv h (by simp) e.symm)
    · exact List.mem_cons.mpr (Or.inl (ht h (by simp) k (by simp) e.symm).symm)
    · apply List.mem_cons_of_mem
      apply ih k he
      · exact fun x hx => hv x (List.mem_cons_of_mem _ hx)
      · exact fun x hx y hy => ht x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

/-- A walk starting outside a vertex and visiting it has an entering step. -/
theorem entered {tag : Nat → Nat → Nat} {h t a : Nat} {ks : List Nat}
    (hne : h ≠ t) (visit : t ∈ h :: ks) (mark : ∀ x, x ≠ t → tag x t = a) :
    a ∈ tags tag h ks := by
  induction ks generalizing h with
  | nil => simp_all
  | cons k ks ih =>
    rcases List.mem_cons.mp visit with e | visit
    · exact False.elim (hne e.symm)
    · by_cases ek : k = t
      · subst k
        exact List.mem_cons.mpr (Or.inl (mark _ hne).symm)
      · exact List.mem_cons_of_mem _ (ih ek visit)

/-- A walk ending outside a visited vertex has a leaving step. -/
theorem departed {tag : Nat → Nat → Nat} {h t a : Nat} {ks : List Nat}
    (hne : endpoint h ks ≠ t) (visit : t ∈ h :: ks) (mark : ∀ x, x ≠ t → tag t x = a) :
    a ∈ tags tag h ks := by
  induction ks generalizing h with
  | nil => simp_all [endpoint]
  | cons k ks ih =>
    by_cases later : t ∈ k :: ks
    · exact List.mem_cons_of_mem _ (ih hne later)
    · have e : t = h := (List.mem_cons.mp visit).resolve_right later
      have ek : k ≠ t := fun eq => later (by simp [eq])
      subst h
      exact List.mem_cons.mpr (Or.inl (mark _ ek).symm)

def bill (w : Nat → Nat) (obligations : List Nat) : Nat := (obligations.map w).sum

theorem bill_erase_le (w : Nat → Nat) (a : Nat) (xs : List Nat) :
    bill w xs ≤ w a + bill w (xs.erase a) := by
  induction xs with
  | nil => simp [bill]
  | cons x xs ih =>
    by_cases e : x = a
    · subst x
      simp [bill]
    · simp [bill, e] at ih ⊢
      omega

/-- All the quantified walks in this lower bound may have arbitrary length.
The tag weights can be chosen separately for each application. -/
theorem cover_lower_bound (tag : Nat → Nat → Nat) (w : Nat → Nat)
    (h : Nat) (ks : List Nat) (required : List Nat) (nd : required.Nodup)
    (hc : ∀ a ∈ required, a ∈ tags tag h ks)
    (hp : ∀ x y, (x,y) ∈ steps h ks → w (tag x y) ≤ distance x y) :
    bill w required ≤ length h ks := by
  induction ks generalizing h required with
  | nil =>
    cases required with
    | nil => simp [bill, length]
    | cons r rs => exact False.elim (by simpa [tags] using hc r (by simp))
  | cons k ks ih =>
    have hc' : ∀ a ∈ required.erase (tag h k), a ∈ tags tag k ks := by
      intro a ha
      have mem := hc a (List.mem_of_mem_erase ha)
      rcases List.mem_cons.mp mem with eq | last
      · subst a
        exact False.elim (nd.not_mem_erase ha)
      · exact last
    have next := ih k _ (nd.erase _) hc'
      (fun x y hy => hp x y (List.mem_cons_of_mem _ hy))
    have pay := hp h k (by simp [steps])
    have total := bill_erase_le w (tag h k) required
    simp only [length]
    omega

end HiddenDegree.Walk
