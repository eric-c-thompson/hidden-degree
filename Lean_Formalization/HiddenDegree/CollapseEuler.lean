import HiddenDegree.CollapseLower

/-! The even-parameter Euler walk before count-five insertion. -/
namespace HiddenDegree.CollapseEuler
open Walk FigureTwo CollapseFamily

/-- One four-edge circuit for each successive pair of odd leaves, ending
at zero before starting the next circuit. -/
def paired (q : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (32*n+8) :: (16*q) :: (32*n+24) :: 0 :: paired q n

private def atLeaf (q a i : Nat) : Prop :=
  a = 32*i+16 ∨ a = 16*i+8 ∨ a = 16*q+16*i+8

private theorem emission_paired (q n a : Nat) :
    a ∈ emissions 0 0 (paired q n) ↔ a = 0 ∨ (0 < n ∧ a = 32*q) ∨
      ∃ i < 2*n, atLeaf q a i := by
  induction n with
  | zero => simp [paired, emissions]
  | succ n ih =>
    have splitLeaves : (∃ i < 2*(n+1), atLeaf q a i) ↔
        (∃ i < 2*n, atLeaf q a i) ∨ atLeaf q a (2*n) ∨ atLeaf q a (2*n+1) := by
      constructor
      · rintro ⟨i,hi,he⟩
        by_cases h : i < 2*n
        · exact Or.inl ⟨i,h,he⟩
        · have e : i = 2*n ∨ i = 2*n+1 := by omega
          rcases e with rfl | rfl
          · exact Or.inr (Or.inl he)
          · exact Or.inr (Or.inr he)
      · rintro (⟨i,hi,he⟩ | he | he)
        · exact ⟨i,by omega,he⟩
        · exact ⟨_,by omega,he⟩
        · exact ⟨_,by omega,he⟩
    rw [splitLeaves]
    simp only [paired, emissions, List.mem_cons, ih]
    generalize (∃ i < 2*n, atLeaf q a i) = present
    simp only [atLeaf]
    clear ih splitLeaves
    by_cases hp : present <;> simp [hp] <;> constructor <;> intro H <;> omega

private theorem paired_length {q n : Nat} (hn : 2*n ≤ q) :
    length 0 (paired q n) = n * (32*q) := by
  induction n with
  | zero => simp [paired, length]
  | succ n ih =>
    simp only [paired, length, distance, ih (by omega), Nat.succ_mul]
    omega

private theorem paired_closed (q n : Nat) : endpoint 0 (paired q n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem original_by_leaves {q a : Nat} :
    a ∈ original q ↔ a = 5 ∨ a = 10 ∨ a = 0 ∨ a = 32*q ∨ ∃ i < q, atLeaf q a i := by
  rw [mem_original]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · right; right; right; right
      exact ⟨a/32,by omega, Or.inl (by omega)⟩
    · right; right; right; right
      by_cases lo : a < 16*q
      · exact ⟨a/16,by omega,Or.inr (Or.inl (by omega))⟩
      · exact ⟨a/16-q,by omega, Or.inr (Or.inr (by omega))⟩
  · rintro (h | h | h | h | ⟨i,hi,h⟩) <;> try omega
    unfold atLeaf at h
    omega

/-- For q = 2n > 0, this family of tours exactly attains the quadratic
bound including the pendant cost. -/
theorem before_even_parameter (n : Nat) (hn : 0 < n) :
    ∃ ks, OddAdmissible ks ∧ (∀ a, a ∈ emissions 0 0 ks ↔ a ∈ original (2*n)) ∧
      1 + length 0 ks = 16*(2*n)*(2*n)+11 := by
  refine ⟨5 :: 0 :: paired (2*n) n, paired_closed .., ?_, ?_⟩
  · intro a
    rw [original_by_leaves]
    simp only [emissions, List.mem_cons, emission_paired, hn, true_and]
    generalize (∃ i < 2*n, atLeaf (2*n) a i) = present
    by_cases hp : present <;> simp [hp] <;> constructor <;> intro H <;> omega
  · simp only [length, paired_length (by omega : 2*n ≤ 2*n), distance]
    have e : n * (32 * (2*n)) = 16 * (2*n) * (2*n) := by
      rw [Nat.mul_assoc 16, Nat.mul_left_comm n]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

/-- With an unpaired leaf the final trip to the far pole and back repeats
both edges on that leaf's path. -/
theorem before_odd_parameter (n : Nat) :
    ∃ ks, OddAdmissible ks ∧ (∀ a, a ∈ emissions 0 0 ks ↔ a ∈ original (2*n+1)) ∧
      1 + length 0 ks = 16*(2*n+1)*(2*n+1)+16*(2*n+1)+11 := by
  let q := 2*n+1
  let last := 32*n+8
  refine ⟨5 :: 0 :: last :: (16*q) :: last :: 0 :: paired q n, paired_closed .., ?_, ?_⟩
  · intro a
    rw [original_by_leaves]
    have finalLeaf : (∃ i < 2*n+1, atLeaf q a i) ↔
        (∃ i < 2*n, atLeaf q a i) ∨ atLeaf q a (2*n) := by
      constructor
      · rintro ⟨i,hi,h⟩
        by_cases e : i = 2*n
        · exact Or.inr (e ▸ h)
        · exact Or.inl ⟨i,by omega,h⟩
      · rintro (⟨i,hi,h⟩ | h)
        · exact ⟨i,by omega,h⟩
        · exact ⟨2*n,by omega,h⟩
    change _ ↔ a = 5 ∨ a = 10 ∨ a = 0 ∨ a = 32*q ∨ ∃ i < 2*n+1, atLeaf q a i
    rw [finalLeaf]
    simp only [emissions, List.mem_cons, emission_paired]
    generalize (∃ i < 2*n, atLeaf q a i) = present
    simp only [atLeaf, last, q]
    clear finalLeaf
    by_cases hp : present <;> simp [hp] <;> constructor <;> intro H <;> omega
  · simp only [length, paired_length (by dsimp [q]; omega : 2*n ≤ q), distance]
    have e : n*(32*q) + 16*q = 16*q*q := by
      calc
        _ = 16*q * (2*n) + 16*q := by
          congr 1
          change n*((16*2)*q) = (16*q)*(2*n)
          ac_rfl
        _ = 16*q*q := (Nat.mul_succ (16*q) (2*n)).symm
    dsimp [last, q] at *
    omega

private def Cross (j x y : Nat) : Prop := (x ≤ j ∧ j < y) ∨ (y ≤ j ∧ j < x)
private instance (j x y : Nat) : Decidable (Cross j x y) := by unfold Cross; infer_instance

private def crossingSteps (j h : Nat) (ks : List Nat) :=
  (steps h ks).filter fun e => decide (Cross j e.1 e.2)

private def crossings (j h : Nat) (ks : List Nat) := (crossingSteps j h ks).length

private theorem crossings_cons (j h k : Nat) (ks : List Nat) :
    crossings j h (k :: ks) = (if Cross j h k then 1 else 0) + crossings j k ks := by
  by_cases he : Cross j h k <;> simp [he,crossings,crossingSteps,steps,Nat.add_comm]

private theorem crossings_parity (j h : Nat) (ks : List Nat) :
    (crossings j h ks + (if j < h then 1 else 0) +
      (if j < endpoint h ks then 1 else 0)) % 2 = 0 := by
  induction ks generalizing h with
  | nil => by_cases t : j < h <;> simp [crossings,crossingSteps,steps,endpoint,t]
  | cons k ks ih =>
    have prev := ih k
    rw [crossings_cons]
    simp only [endpoint, Cross]
    by_cases a : j < h <;> by_cases b : j < k <;> by_cases c : j < endpoint k ks <;>
      simp [← Nat.not_lt, a,b,c] at prev ⊢ <;> omega

private def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => partialSum f n + f n

private theorem sum_add (f g : Nat → Nat) (n : Nat) :
    partialSum (fun j => f j + g j) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [partialSum,ih]; omega

private theorem edge_cuts (x y n : Nat) :
    partialSum (fun j => if Cross j x y then 1 else 0) n =
      distance (min n x) (min n y) := by
  induction n with
  | zero => simp [partialSum,distance]
  | succ n ih =>
    rw [partialSum, ih]
    unfold distance Cross
    split <;> omega

private theorem cuts_le_length (h n : Nat) (ks : List Nat) :
    partialSum (fun j => crossings j h ks) n ≤ length h ks := by
  induction ks generalizing h with
  | nil =>
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => simpa [partialSum,crossings,crossingSteps,steps] using ih
  | cons k ks ih =>
    simp only [crossings_cons, sum_add, edge_cuts, length]
    have ht := ih k
    unfold distance
    omega

private theorem cardinal_inclusion {xs ys : List Nat} (nd : xs.Nodup)
    (hs : ∀ n ∈ xs, n ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ ys := hs x (by simp)
    obtain ⟨hx',nd'⟩ := List.nodup_cons.mp nd
    have incl : ∀ n ∈ xs, n ∈ ys.erase x := by
      intro n hn
      have ne : n ≠ x := fun e => hx' (e ▸ hn)
      exact (List.mem_erase_of_ne ne).mpr (hs n (by simp [hn]))
    have rest := ih nd' incl
    rw [List.length_erase_of_mem hx] at rest
    have pos : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private def selected (q j i : Nat) :=
  if j < 16*i+8 then 16*i+8 else 16*q+16*i+8

private def requirements (q j n : Nat) : List Nat :=
  match n with
  | 0 => if j < 5 then [32*q+1,32*q+2] else []
  | n+1 => selected q j n :: requirements q j n

private theorem mem_requirements (q j n a : Nat) :
    a ∈ requirements q j n ↔ (j < 5 ∧ (a = 32*q+1 ∨ a = 32*q+2)) ∨
      ∃ i < n, a = selected q j i := by
  induction n with
  | zero => by_cases h : j < 5 <;> simp [requirements,h]
  | succ n ih =>
    simp only [requirements,List.mem_cons,ih]
    constructor
    · rintro (he | hp | ⟨i,hi,he⟩)
      · exact Or.inr ⟨n,by omega,he⟩
      · exact Or.inl hp
      · exact Or.inr ⟨i,by omega,he⟩
    · rintro (hp | ⟨i,hi,he⟩)
      · exact Or.inr (Or.inl hp)
      · by_cases e : i = n
        · exact Or.inl (e ▸ he)
        · exact Or.inr (Or.inr ⟨i,by omega,he⟩)

private theorem req_nodup (q j n : Nat) (hn : n ≤ q) : (requirements q j n).Nodup := by
  induction n with
  | zero => by_cases h : j < 5 <;> simp [requirements,h]
  | succ n ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (by omega)⟩
    intro hm
    rcases (mem_requirements ..).mp hm with ⟨_,he⟩ | ⟨i,hi,he⟩
    · unfold selected at he
      split at he <;> omega
    · unfold selected at he
      split at he <;> split at he <;> omega

private theorem req_length (q j n : Nat) :
    (requirements q j n).length = n + if j < 5 then 2 else 0 := by
  induction n with
  | zero => by_cases h : j < 5 <;> simp [requirements,h]
  | succ n ih => simp [requirements,ih,Nat.add_right_comm]

private def eventTag (q x y : Nat) :=
  if y = 5 ∧ x ≠ 5 then 32*q+1 else if x = 5 ∧ y ≠ 5 then 32*q+2 else x+y

private theorem tags_as_steps (t : Nat → Nat → Nat) (h : Nat) (ks : List Nat) :
    tags t h ks = (steps h ks).map (fun e => t e.1 e.2) := by
  induction ks generalizing h with
  | nil => rfl
  | cons k ks ih => simp [tags,steps,ih]

private theorem required_crosses {q j x y : Nat} (hq : 0 < q) (hj : j < 16*q)
    (hx : x ∈ core q) (hy : y ∈ core q) (ha : x+y ∈ original q)
    (req : eventTag q x y ∈ requirements q j q) : Cross j x y := by
  rw [mem_core] at hx hy
  rw [mem_original] at ha
  rw [mem_requirements] at req
  unfold eventTag at req
  unfold Cross
  rcases req with ⟨pendant,he⟩ | ⟨i,hi,he⟩
  · split at he <;> try omega
    split at he <;> omega
  · unfold selected at he
    repeat' split at he
    all_goals omega

private theorem required_visited {q j : Nat} (hq : 0 < q) (ks : List Nat)
    (closedWalk : OddAdmissible ks) (labels : ∀ a, a ∈ emissions 0 0 ks ↔ a ∈ original q) :
    ∀ a ∈ requirements q j q, a ∈ tags (eventTag q) 0 ks := by
  have h0 : 0 ∈ original q := (mem_original ..).mpr (by omega)
  have path := walk_vertices_reachable ks (show Reaches (original q) 0 0 from .refl h0)
    (fun n => (labels n).mp)
  have coreV (x : Nat) (hx : x ∈ 0 :: ks) := (mem_core ..).mp ((original_component hq _).mp (path _ hx))
  have visit : 5 ∈ 0 :: ks := by
    obtain ⟨x,hx,y,hy,he⟩ := emission_representation 0 ks
      ((labels 5).mpr ((mem_original ..).mpr (Or.inl rfl)))
    have ax := coreV x hx
    have ay := coreV y hy
    have ee : x = 5 ∨ y = 5 := by omega
    rcases ee with rfl | rfl
    · exact hx
    · exact hy
  intro a hreq
  rcases (mem_requirements ..).mp hreq with ⟨_,rfl | rfl⟩ | ⟨i,hi,rfl⟩
  · exact entered (by decide : 0 ≠ 5) visit (fun x hx => by simp [eventTag,hx])
  · have hend : endpoint 0 ks ≠ 5 := by rw [show endpoint 0 ks = 0 from closedWalk]; decide
    exact departed hend visit (fun x hx => by simp [eventTag,hx])
  · have shape : selected q j i % 16 = 8 ∧ selected q j i < 32*q := by
      unfold selected; split <;> omega
    apply tags_of_emission 0 ks ((labels _).mpr ((mem_original ..).mpr (by omega)))
    · intro x hx
      have := coreV x hx
      omega
    · intro x hx y hy he
      have ax := coreV x hx
      have ay := coreV y hy
      unfold eventTag
      split <;> try omega
      split <;> omega

private theorem cut_lower {q j : Nat} (hq : 0 < q) (odd : q%2=1) (hj : j < 16*q)
    (ks : List Nat) (closedWalk : OddAdmissible ks)
    (labels : ∀ a, a ∈ emissions 0 0 ks ↔ a ∈ original q) :
    q+1+(if j < 5 then 2 else 0) ≤ crossings j 0 ks := by
  have path := walk_vertices_reachable ks
    (show Reaches (original q) 0 0 from .refl ((mem_original ..).mpr (by omega))) (fun n => (labels n).mp)
  have seen := required_visited (j := j) hq ks closedWalk labels
  have incl : ∀ a ∈ requirements q j q,
      a ∈ (crossingSteps j 0 ks).map (fun e => eventTag q e.1 e.2) := by
    intro a ha
    have hm := seen _ ha
    rw [tags_as_steps] at hm
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := List.mem_map.mp hm
    obtain ⟨vx,vy,hs⟩ := step_data 0 ks hx
    have crossed := required_crosses hq hj ((original_component hq _).mp (path x vx))
      ((original_component hq _).mp (path y vy)) ((labels _).mp hs) ha
    exact List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨hx,decide_eq_true crossed⟩,rfl⟩
  have card := cardinal_inclusion (req_nodup q j q (by omega)) incl
  rw [req_length,List.length_map] at card
  change _ ≤ crossings j 0 ks at card
  have par := crossings_parity j 0 ks
  rw [show endpoint 0 ks = 0 from closedWalk] at par
  simp only [Nat.not_lt_zero, if_false, Nat.add_zero] at par
  split <;> rename_i h <;> simp [h] at card <;> omega

/-- Each cut below the far pole needs q different mandatory spoke
crossings. When q is odd, every closed walk pays for another crossing of
each cut. The first five cuts also see both pendant traversals. -/
theorem before_odd_lower {q : Nat} (hq : 0 < q) (odd : q%2=1) (ks : List Nat)
    (closedWalk : OddAdmissible ks) (labels : ∀ a, a ∈ emissions 0 0 ks ↔ a ∈ original q) :
    16*q*q+16*q+10 ≤ length 0 ks := by
  have allCuts (n : Nat) (hn : n ≤ 16*q) :
      n*(q+1) + 2*min n 5 ≤ partialSum (fun j => crossings j 0 ks) n := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih =>
      have old := ih (by omega)
      have fresh := cut_lower hq odd (by omega : n < 16*q) ks closedWalk labels
      rw [partialSum, Nat.succ_mul n (q+1)]
      by_cases h : n < 5 <;> simp [h] at fresh <;> omega
  have all := allCuts (16*q) (Nat.le_refl _)
  have len := cuts_le_length 0 (16*q) ks
  rw [Nat.mul_succ] at all
  omega

end HiddenDegree.CollapseEuler
