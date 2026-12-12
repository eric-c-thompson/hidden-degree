import Std

/-! Finite, nonempty walks are specified by their initial vertex and their
list of subsequent vertices. Label lists represent sets by membership. -/

namespace HiddenDegree.Walk

/-- Each height emits a regular count, and each transition emits an event count. -/
def emissions (ε : Nat) : Nat → List Nat → List Nat
  | h, [] => [ε + 2 * h]
  | h, k :: ks => (ε + 2 * h) :: (ε + h + k) :: emissions ε k ks

/-- Distance on the nonnegative integer line. -/
def distance (x y : Nat) : Nat := x - y + (y - x)

def length : Nat → List Nat → Nat
  | _, [] => 0
  | h, k :: ks => distance h k + length k ks

def endpoint : Nat → List Nat → Nat
  | h, [] => h
  | _, k :: ks => endpoint k ks

def OddAdmissible (ks : List Nat) : Prop := endpoint 0 ks = 0

def EvenAdmissible (ks : List Nat) : Prop :=
  endpoint 0 ks = 1 ∧ ∀ k ∈ ks, 0 < k

/-- Equality of the underlying sets, independent of order and repetition. -/
def sameSupport {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

theorem sameSupport_iff {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} :
    sameSupport xs ys = true ↔ ∀ n, n ∈ xs ↔ n ∈ ys := by
  simp only [sameSupport, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · intro ⟨h, k⟩ n
    exact ⟨h n, k n⟩
  · intro h
    exact ⟨fun n => (h n).mp, fun n => (h n).mpr⟩

theorem emissions_shift (ε h : Nat) (ks : List Nat) :
    emissions ε h ks = (emissions 0 h ks).map (ε + ·) := by
  induction ks generalizing h with
  | nil => simp [emissions]
  | cons k ks ih => simp [emissions, ih k, Nat.add_assoc]

theorem midpoint (ε h k : Nat) :
    2 * (ε + h + k) = (ε + 2 * h) + (ε + 2 * k) := by omega

theorem omit_stationary_emissions (ε h : Nat) (ks : List Nat) (a : Nat) :
    a ∈ emissions ε h (h :: ks) ↔ a ∈ emissions ε h ks := by
  have hv : ε + 2 * h ∈ emissions ε h ks := by cases ks <;> simp [emissions]
  have he : ε + h + h = ε + 2 * h := by omega
  simp only [emissions, List.mem_cons, he]
  constructor
  · rintro (h₁ | h₂ | h₃)
    · exact h₁ ▸ hv
    · exact h₂ ▸ hv
    · exact h₃
  · exact Or.inr ∘ Or.inr

theorem omit_stationary_length (h : Nat) (ks : List Nat) :
    length h (h :: ks) = length h ks := by simp [length, distance]

def formalVertices (a : List Nat) : List Nat :=
  (a.filter (fun n => n % 2 == 0)).map (· / 2)

theorem mem_formalVertices {a : List Nat} {h : Nat} :
    h ∈ formalVertices a ↔ 2 * h ∈ a := by
  simp only [formalVertices, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨x, ⟨hx, he⟩, hd⟩
    have : x = 2 * h := by omega
    simpa [this] using hx
  · intro hx
    exact ⟨2 * h, ⟨hx, by omega⟩, by omega⟩

/-- Reachability in the manuscript's loopless graph, including the formal
vertex test at the starting point. -/
inductive Reaches (a : List Nat) (start : Nat) : Nat → Prop
  | refl (hs : 2 * start ∈ a) : Reaches a start start
  | step {x y : Nat} (path : Reaches a start x) (hy : 2 * y ∈ a)
      (hne : x ≠ y) (hedge : x + y ∈ a) : Reaches a start y

theorem Reaches.formal {a : List Nat} {s h : Nat} (hp : Reaches a s h) :
    2 * h ∈ a := by cases hp <;> assumption

theorem Reaches.mono {a b : List Nat} (hab : ∀ n ∈ a, n ∈ b)
    {s h : Nat} (hp : Reaches a s h) : Reaches b s h := by
  induction hp with
  | refl h => exact .refl (hab _ h)
  | step _ hy hne he ih => exact .step ih (hab _ hy) hne (hab _ he)

/-- A single allowed bridge opens the entire linked component. -/
theorem Reaches.trans {a : List Nat} {s v c : Nat}
    (hv : Reaches a s v) (hc : Reaches a v c) : Reaches a s c := by
  induction hc with
  | refl _ => exact hv
  | step _ hy hn he ih => exact .step ih hy hn he

theorem opens_component {a : List Nat} {v c z : Nat}
    (hv : Reaches a 0 v) (hz : Reaches a c z) (hc : 2 * c ∈ a)
    (hvc : v ≠ c) : Reaches ((v + c) :: a) 0 z := by
  have inc : ∀ n ∈ a, n ∈ (v + c) :: a := fun _ hn => List.mem_cons_of_mem _ hn
  exact (Reaches.step (hv.mono inc) (inc _ hc) hvc (by simp)).trans (hz.mono inc)

theorem vertex_emission (ε h : Nat) (ks : List Nat) :
    ε + 2 * h ∈ emissions ε h ks := by cases ks <;> simp [emissions]

theorem walk_vertices_reachable {a : List Nat} {s h : Nat} (ks : List Nat)
    (hp : Reaches a s h) (ha : ∀ n ∈ emissions 0 h ks, n ∈ a) :
    ∀ k ∈ h :: ks, Reaches a s k := by
  induction ks generalizing h with
  | nil => simpa using hp
  | cons j js ih =>
    have ht : ∀ n ∈ emissions 0 j js, n ∈ a :=
      fun n hn => ha n (by simp [emissions, hn])
    have hj : Reaches a s j := by
      by_cases e : h = j
      · exact e ▸ hp
      · exact Reaches.step hp (ht _ (by simpa using vertex_emission 0 j js)) e
          (ha _ (by simp [emissions]))
    intro k hk
    rcases List.mem_cons.mp hk with eq | hk
    · exact eq ▸ hp
    · exact ih hj ht k hk

/-- A finite closure certificate can establish that no vertex outside a
candidate list is reachable. The scan includes every formal height. -/
def closed (a c : List Nat) : Bool :=
  c.all fun x => (formalVertices a).all fun y =>
    !(a.contains (x + y)) || c.contains y

theorem reachable_in_closed {a c : List Nat} {s k : Nat}
    (hc : closed a c = true) (hs : s ∈ c) (hp : Reaches a s k) : k ∈ c := by
  induction hp with
  | refl _ => exact hs
  | step path hy hn he ih =>
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hc _ ih) _ (mem_formalVertices.mpr hy)
    simpa [he] using hall

/-- Ordered representatives of a label among the specified vertices. -/
def representatives (vertices : List Nat) (label : Nat) : List (Nat × Nat) :=
  vertices.flatMap fun x =>
    (vertices.filter (fun y => decide (x ≤ y ∧ x + y = label))).map (fun y => (x,y))

theorem mem_representatives {vertices : List Nat} {label x y : Nat} :
    (x,y) ∈ representatives vertices label ↔
      x ∈ vertices ∧ y ∈ vertices ∧ x ≤ y ∧ x + y = label := by
  simp [representatives, List.mem_flatMap, List.mem_map, List.mem_filter,
    and_assoc, and_left_comm, and_comm]

end HiddenDegree.Walk
