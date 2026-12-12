import HiddenDegree.Walk

/-! Exact root-component criterion for finite odd walks (Section 2).
This argument is purely combinatorial. -/
namespace HiddenDegree.Walk

def Valid (a : List Nat) (start : Nat) (ks : List Nat) : Prop :=
  ∀ n ∈ emissions 0 start ks, n ∈ a

theorem endpoint_append (h : Nat) (xs ys : List Nat) :
    endpoint h (xs ++ ys) = endpoint (endpoint h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons k ks ih => exact ih k

theorem mem_emissions_append (ε h n : Nat) (xs ys : List Nat) :
    n ∈ emissions ε h (xs ++ ys) ↔
    n ∈ emissions ε h xs ∨ n ∈ emissions ε (endpoint h xs) ys := by
  induction xs generalizing h with
  | nil =>
    simp only [List.nil_append, emissions, endpoint, List.mem_singleton]
    constructor
    · exact Or.inr
    · rintro (rfl | hn)
      · exact vertex_emission _ _ _
      · exact hn
  | cons k ks ih =>
    simp only [List.cons_append, emissions, List.mem_cons, endpoint, ih k]
    simp only [or_assoc]

theorem valid_append {a : List Nat} {h : Nat} {xs ys : List Nat}
    (hx : Valid a h xs) (hy : Valid a (endpoint h xs) ys) :
    Valid a h (xs ++ ys) := by
  intro n hn
  exact ((mem_emissions_append _ _ _ _ _).mp hn).elim (hx n) (hy n)

/-- Extend a closed excursion at the destination of a path to a closed
excursion at its start. All of its labels survive the return journey. -/
theorem enclose {a : List Nat} {s h : Nat} (p : Reaches a s h) :
    ∀ (ks : List Nat), endpoint h ks = h → Valid a h ks →
    ∃ ws, endpoint s ws = s ∧ Valid a s ws ∧
      ∀ n ∈ emissions 0 h ks, n ∈ emissions 0 s ws := by
  induction p with
  | refl _ =>
    intro ks he hv
    exact ⟨ks, he, hv, fun _ hn => hn⟩
  | @step x y p hy _ he ih =>
    intro ks hk hv
    let inner := y :: (ks ++ [x])
    have close : endpoint x inner = x := by simp [inner, endpoint, endpoint_append]
    have back : Valid a (endpoint y ks) [x] := by
      rw [hk]
      intro n hn
      simp [emissions] at hn
      rcases hn with rfl | rfl | rfl
      · exact hy
      · simpa [Nat.add_comm] using he
      · exact p.formal
    have valid : Valid a x inner := by
      intro n hn
      simp only [inner, emissions, List.mem_cons, Nat.zero_add] at hn
      rcases hn with rfl | rfl | hn
      · exact p.formal
      · exact he
      · exact valid_append hv back _ hn
    obtain ⟨ws, hw, hwv, hmem⟩ := ih inner close valid
    refine ⟨ws, hw, hwv, ?_⟩
    intro n hn
    apply hmem
    have ht := (mem_emissions_append 0 y n ks [x]).mpr (Or.inl hn)
    simp [inner, emissions, ht]

theorem collect_sum {a : List Nat} {s x y n : Nat} (hx : Reaches a s x)
    (hy : Reaches a s y) (he : x + y = n) (hn : n ∈ a) :
    ∃ ws, endpoint s ws = s ∧ Valid a s ws ∧ n ∈ emissions 0 s ws := by
  subst n
  have hv : Valid a x [y,x] := by
    intro m hm
    simp [emissions] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact hx.formal
    · exact hn
    · exact hy.formal
    · simpa [Nat.add_comm] using hn
    · exact hx.formal
  obtain ⟨ws, hw, ha, hl⟩ := enclose hx [y,x] rfl hv
  exact ⟨ws, hw, ha, hl _ (by simp [emissions])⟩

theorem collect_many {a : List Nat} {s : Nat} (hs : 2 * s ∈ a)
    (needed : List Nat)
    (each : ∀ n ∈ needed, ∃ ws, endpoint s ws = s ∧ Valid a s ws ∧ n ∈ emissions 0 s ws) :
    ∃ ws, endpoint s ws = s ∧ Valid a s ws ∧
      ∀ n ∈ needed, n ∈ emissions 0 s ws := by
  induction needed with
  | nil =>
    refine ⟨[], rfl, ?_, by simp⟩
    intro n hn
    simpa [emissions] using (show n = 2 * s from by simpa [emissions] using hn) ▸ hs
  | cons m ms ih =>
    obtain ⟨xs, hx, hvx, hm⟩ := each m (by simp)
    obtain ⟨ys, hy, hvy, hr⟩ := ih (fun n hn => each n (by simp [hn]))
    refine ⟨xs ++ ys, by rw [endpoint_append, hx, hy],
      valid_append hvx (by simpa [hx] using hvy), ?_⟩
    intro n hn
    rw [mem_emissions_append, hx]
    rcases List.mem_cons.mp hn with rfl | hn
    · exact Or.inl hm
    · exact Or.inr (hr n hn)

theorem emission_representation {n : Nat} (h : Nat) (ks : List Nat)
    (he : n ∈ emissions 0 h ks) :
    ∃ x ∈ h :: ks, ∃ y ∈ h :: ks, x + y = n := by
  induction ks generalizing h with
  | nil =>
    have hn : n = 2 * h := by simpa [emissions] using he
    exact ⟨h, by simp, h, by simp, by omega⟩
  | cons k ks ih =>
    simp only [emissions, List.mem_cons, Nat.zero_add] at he
    rcases he with he | he | he
    · exact ⟨h, by simp, h, by simp, by omega⟩
    · exact ⟨h, by simp, k, by simp, he.symm⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := ih _ he
      exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hxy⟩

def OddWalkRealizable (a : List Nat) : Prop :=
  ∃ ks, OddAdmissible ks ∧ ∀ n, n ∈ emissions 0 0 ks ↔ n ∈ a

/-- The root-component criterion, with both directions and no hypothesis of
polynomial realization. -/
theorem root_component_criterion (a : List Nat) :
    OddWalkRealizable a ↔
      0 ∈ a ∧ ∀ n ∈ a, ∃ x y, Reaches a 0 x ∧ Reaches a 0 y ∧ x + y = n := by
  constructor
  · rintro ⟨ks, _, h⟩
    have h0 : 0 ∈ a := (h 0).mp (vertex_emission 0 0 ks)
    have reach := walk_vertices_reachable ks (show Reaches a 0 0 from .refl h0)
      (fun n => (h n).mp)
    refine ⟨h0, ?_⟩
    intro n hn
    obtain ⟨x, hx, y, hy, he⟩ := emission_representation 0 ks ((h n).mpr hn)
    exact ⟨x,y,reach x hx,reach y hy,he⟩
  · rintro ⟨h0,hr⟩
    have each : ∀ n ∈ a, ∃ ws, endpoint 0 ws = 0 ∧ Valid a 0 ws ∧ n ∈ emissions 0 0 ws := by
      intro n hn
      obtain ⟨x,y,hx,hy,he⟩ := hr n hn
      exact collect_sum hx hy he hn
    obtain ⟨ws, he, hv, hc⟩ := collect_many (s := 0) h0 a each
    exact ⟨ws,he,fun n => ⟨hv n,hc n⟩⟩

theorem insertion_realizable {a : List Nat} {v c : Nat} (ha : OddWalkRealizable a)
    (hv : Reaches a 0 v) (hc : 2 * c ∈ a) (hne : v ≠ c) :
    OddWalkRealizable ((v + c) :: a) := by
  obtain ⟨h0, hr⟩ := (root_component_criterion a).mp ha
  have inc : ∀ n ∈ a, n ∈ (v + c) :: a := fun _ hn => List.mem_cons_of_mem _ hn
  apply (root_component_criterion _).mpr
  refine ⟨inc _ h0, ?_⟩
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hn
  · exact ⟨v,c,hv.mono inc,opens_component hv (.refl hc) hc hne,rfl⟩
  · obtain ⟨x,y,hx,hy,he⟩ := hr n hn
    exact ⟨x,y,hx.mono inc,hy.mono inc,he⟩

end HiddenDegree.Walk
