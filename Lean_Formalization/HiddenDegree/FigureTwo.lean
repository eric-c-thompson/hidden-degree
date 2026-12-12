import HiddenDegree.Walk

/-! The graph, walks and arithmetic in Figure 2. The lists below specify
heights (not counts). Exact support gives a statement about every natural
label. All finite checks use kernel reduction. -/

namespace HiddenDegree.FigureTwo
open Walk

def oddNumbers (count : Nat) : List Nat :=
  (List.range count).map fun i => 2 * i + 1

def twoPoleLabels (q : Nat) : List Nat :=
  ((0 :: (2 * q) :: oddNumbers q).map (2 * ·)) ++ oddNumbers (2 * q)

def original (q : Nat) : List Nat :=
  5 :: 10 :: (twoPoleLabels q).map (8 * ·)

def enlarged (q : Nat) : List Nat := 4 :: original q

def core (q : Nat) : List Nat :=
  0 :: 5 :: (16 * q) :: (oddNumbers q).map (8 * ·)

def hiddenRow (q : Nat) : List Nat := (oddNumbers (2 * q)).map (4 * ·)

/-- The original even-q Euler traversal at q = 8, starting at 0. -/
def before : List Nat :=
  [5,0,8,128,24,0,40,128,56,0,72,128,88,0,104,128,120,0]

/-- The two excursions and the private pendant in panel (b), starting at 0. -/
def after : List Nat :=
  [5,0,8,40,72,104,128,120,88,56,24,0,
   4,20,36,52,68,84,100,116,124,108,92,76,60,44,28,12,4,0]

/-- The pre-insertion path starting at 4 visiting both lower rows. -/
def lowerPath : List Nat :=
  [20,36,52,68,84,100,116,124,108,92,76,60,44,28,12,4]

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem before_walk :
    OddAdmissible before ∧ 1 + length 0 before = 1035 ∧
    ∀ a, a ∈ emissions 0 0 before ↔ a ∈ original 8 := by
  exact ⟨rfl, by decide, sameSupport_iff.mp (by decide)⟩

theorem after_walk :
    OddAdmissible after ∧ 1 + length 0 after = 515 ∧
    ∀ a, a ∈ emissions 0 0 after ↔ a ∈ enlarged 8 := by
  exact ⟨rfl, by decide, sameSupport_iff.mp (by decide)⟩

theorem after_actual_counts :
    ∀ n, n ∈ emissions 1 0 after ↔ n ∈ (original 8).map (1 + ·) ∨ n = 5 := by
  intro n
  rw [emissions_shift]
  simp only [List.mem_map, enlarged, after_walk.2.2, List.mem_cons]
  constructor
  · rintro ⟨a, (rfl | ha), rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨_, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | rfl)
    · exact ⟨_, Or.inr ha, rfl⟩
    · exact ⟨4, Or.inl rfl, rfl⟩

theorem original_formal_heights :
    ∀ h, h ∈ formalVertices (original 8) ↔ h ∈ core 8 ++ hiddenRow 8 :=
  sameSupport_iff.mp (by decide)

theorem enlarged_formal_heights :
    ∀ h, h ∈ formalVertices (enlarged 8) ↔ h ∈ 2 :: (core 8 ++ hiddenRow 8) :=
  sameSupport_iff.mp (by decide)

theorem original_root_component (h : Nat) :
    Reaches (original 8) 0 h ↔ h ∈ core 8 := by
  constructor
  · exact reachable_in_closed (by decide) (by decide)
  · intro hh
    have covered : ∀ k, k ∈ core 8 ↔ k ∈ 0 :: before := sameSupport_iff.mp (by decide)
    exact walk_vertices_reachable before (.refl (by decide))
      (fun n => (before_walk.2.2 n).mp) _ ((covered _).mp hh)

theorem original_lower_component (h : Nat) :
    Reaches (original 8) 4 h ↔ h ∈ hiddenRow 8 := by
  constructor
  · exact reachable_in_closed (by decide) (by decide)
  · intro hh
    have valid : (emissions 0 4 lowerPath).all ((original 8).contains ·) = true := by decide
    have covered : ∀ k, k ∈ hiddenRow 8 ↔ k ∈ 4 :: lowerPath := sameSupport_iff.mp (by decide)
    exact walk_vertices_reachable lowerPath (.refl (by decide))
      (fun n hn => List.contains_iff_mem.mp (List.all_eq_true.mp valid n hn))
      _ ((covered _).mp hh)

theorem enlarged_connected (h : Nat) :
    Reaches (enlarged 8) 0 h ↔ h ∈ formalVertices (enlarged 8) := by
  constructor
  · intro p
    exact mem_formalVertices.mpr p.formal
  · intro hh
    have covered : ∀ k, k ∈ core 8 ++ hiddenRow 8 ↔ k ∈ 0 :: after :=
      sameSupport_iff.mp (by decide)
    have hp := walk_vertices_reachable after (show Reaches (enlarged 8) 0 0 from .refl (by decide))
      (fun n => (after_walk.2.2 n).mp)
    rcases List.mem_cons.mp ((enlarged_formal_heights h).mp hh) with eq | hh
    · subst h
      exact .step (hp 8 (by decide)) (by decide) (by decide) (by decide)
    · exact hp _ ((covered _).mp hh)

/-- Every ordered representation of normalized 120 in the original root
component uses the indicated endpoints. This also rules out a vertex emission. -/
theorem compulsory_121 {x y : Nat} (hx : Reaches (original 8) 0 x)
    (hy : Reaches (original 8) 0 y) (hxy : x ≤ y) (hs : 1 + x + y = 121) :
    x = 0 ∧ y = 120 := by
  have mem : (x,y) ∈ representatives (core 8) 120 := mem_representatives.mpr
    ⟨(original_root_component _).mp hx, (original_root_component _).mp hy, hxy, by omega⟩
  have hrep : representatives (core 8) 120 = [(0,120)] := by decide
  simpa [hrep] using mem

theorem opens_121 :
    ¬ Reaches (original 8) 0 60 ∧ Reaches (enlarged 8) 0 60 ∧
      (1 + 2 * 60 : Nat) = 121 := by
  exact ⟨fun h => (by decide : 60 ∉ core 8) ((original_root_component _).mp h),
    (enlarged_connected _).mpr (by decide), rfl⟩

def edges (a : List Nat) : List (Nat × Nat) :=
  (formalVertices a).flatMap fun x =>
    ((formalVertices a).filter (fun y => decide (x < y) && a.contains (x + y))).map
      (fun y => (x,y))

theorem mem_edges {a : List Nat} {x y : Nat} :
    (x,y) ∈ edges a ↔
      2 * x ∈ a ∧ 2 * y ∈ a ∧ x < y ∧ x + y ∈ a := by
  simp [edges, List.mem_flatMap, List.mem_map, List.mem_filter, mem_formalVertices,
    and_assoc, and_left_comm, and_comm]

/-- Exhaustive difference of the two graphs, including the unused vertex. -/
theorem added_edges (x y : Nat) :
    (x,y) ∈ edges (enlarged 8) ∧ (x,y) ∉ edges (original 8) ↔
      (x = 0 ∧ y = 4) ∨ (x = 2 ∧ y = 8) := by
  have hdiff : ∀ e, e ∈ (edges (enlarged 8)).filter
      (fun p => !((edges (original 8)).contains p)) ↔ e ∈ [(0,4),(2,8)] :=
    sameSupport_iff.mp (by decide)
  simpa using hdiff (x,y)

theorem largest_label :
    256 ∈ enlarged 8 ∧ ∀ n ∈ enlarged 8, n ≤ 256 := by
  have h : (enlarged 8).all (fun n => decide (n ≤ 256)) = true := by decide
  exact ⟨by decide, fun n hn => of_decide_eq_true (List.all_eq_true.mp h n hn)⟩

/-- The lower-cost tree in the supplementary program uses one edge from each
of the following parents. All edges point from a lower to a higher vertex. -/
def tree : List (Nat × Nat) := [
  (0,5),(0,4),(4,12),(120,128),
  (0,8),(8,40),(40,72),(72,104),
  (0,24),(24,56),(56,88),(88,120),
  (4,20),(20,36),(36,52),(52,68),(68,84),(84,100),(100,116),
  (12,28),(28,44),(44,60),(60,76),(76,92),(92,108),(108,124)]

/-- Each old vertex except zero occurs exactly once as a child and all
parents are smaller old vertices. This certifies a rooted spanning tree on
the 27 old vertices. The additional vertex 2 is outside this tree. -/
theorem tree_certificate :
    (tree.map Prod.snd).Nodup ∧
    (∀ h, h ∈ tree.map Prod.snd ↔ h ∈ (core 8 ++ hiddenRow 8).erase 0) ∧
    (∀ e ∈ tree, e ∈ edges (enlarged 8) ∧ e.1 ∈ core 8 ++ hiddenRow 8 ∧ e.1 < e.2) ∧
    tree.length = 26 ∧ (tree.map (fun e => distance e.1 e.2)).sum = 473 ∧
    1 + 2 * (tree.map (fun e => distance e.1 e.2)).sum = 947 := by
  refine ⟨by decide, sameSupport_iff.mp (by decide), ?_, by decide, by decide, by decide⟩
  have cert : tree.all (fun e => decide
      (e ∈ edges (enlarged 8) ∧ e.1 ∈ core 8 ++ hiddenRow 8 ∧ e.1 < e.2)) = true := by decide
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp cert e he)

end HiddenDegree.FigureTwo
