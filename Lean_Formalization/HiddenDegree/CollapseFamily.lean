import HiddenDegree.FigureTwo
import HiddenDegree.WalkRealizability
import HiddenDegree.Parity

/-! The arithmetic of the primitive count-five family in Theorem 6.7.
All vertex and edge tests below are for the sets of the manuscript,
using the normalized odd labels of the FigureTwo module. -/

namespace HiddenDegree.CollapseFamily
open Walk FigureTwo

theorem mem_oddNumbers (n k : Nat) :
    n ∈ oddNumbers k ↔ n % 2 = 1 ∧ n < 2 * k := by
  simp only [oddNumbers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨n / 2, by omega, by omega⟩

theorem mem_twoPoleLabels (n q : Nat) :
    n ∈ twoPoleLabels q ↔ n = 0 ∨ n = 4*q ∨ (n % 4 = 2 ∧ n < 4*q) ∨
      (n % 2 = 1 ∧ n < 4*q) := by
  simp only [twoPoleLabels, List.mem_append, List.mem_map, List.mem_cons, mem_oddNumbers]
  constructor
  · rintro (⟨v, hv, rfl⟩ | h)
    · omega
    · omega
  · rintro (rfl | rfl | hv | ho)
    · exact Or.inl ⟨0, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨2*q, Or.inr (Or.inl rfl), by omega⟩
    · exact Or.inl ⟨n/2, Or.inr (Or.inr ⟨by omega, by omega⟩), by omega⟩
    · exact Or.inr (by omega)

theorem mem_original (n q : Nat) :
    n ∈ original q ↔ n = 5 ∨ n = 10 ∨ n = 0 ∨ n = 32*q ∨
      (n % 32 = 16 ∧ n < 32*q) ∨ (n % 16 = 8 ∧ n < 32*q) := by
  simp only [original, List.mem_cons, List.mem_map, mem_twoPoleLabels]
  constructor
  · rintro (h | h | ⟨a, ha, rfl⟩) <;> omega
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n/8, by omega, by omega⟩)

theorem mem_core (n q : Nat) :
    n ∈ core q ↔ n = 0 ∨ n = 5 ∨ n = 16*q ∨ (n % 16 = 8 ∧ n < 16*q) := by
  simp only [core, List.mem_cons, List.mem_map, mem_oddNumbers]
  constructor
  · rintro (h | h | h | ⟨i, hi, rfl⟩) <;> omega
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨n/8, by omega, by omega⟩))

theorem mem_hiddenRow (n q : Nat) :
    n ∈ hiddenRow q ↔ n % 8 = 4 ∧ n < 16*q := by
  simp only [hiddenRow, List.mem_map, mem_oddNumbers]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨n/4, by omega, by omega⟩

theorem original_heights (n q : Nat) :
    n ∈ formalVertices (original q) ↔ n ∈ core q ∨ n ∈ hiddenRow q := by
  rw [mem_formalVertices, mem_original, mem_core, mem_hiddenRow]
  omega

theorem enlarged_heights (n q : Nat) :
    n ∈ formalVertices (enlarged q) ↔ n = 2 ∨ n ∈ core q ∨ n ∈ hiddenRow q := by
  simp only [mem_formalVertices, enlarged, List.mem_cons, mem_original, mem_core, mem_hiddenRow]
  omega

theorem no_mixed_edge {x y q : Nat} (hx : x ∈ core q) (hy : y ∈ hiddenRow q) :
    x + y ∉ original q := by
  rw [mem_core] at hx
  rw [mem_hiddenRow] at hy
  rw [mem_original]
  omega

theorem original_component {q : Nat} (hq : 0 < q) (v : Nat) :
    Reaches (original q) 0 v ↔ v ∈ core q := by
  constructor
  · intro reachable
    induction reachable with
    | refl _ => exact (mem_core _ _).mpr (Or.inl rfl)
    | step _ hy _ he ih =>
      rcases (original_heights _ _).mp (mem_formalVertices.mpr hy) with h | h
      · exact h
      · exact False.elim (no_mixed_edge ih h he)
  · intro hv
    have root : Reaches (original q) 0 0 := .refl ((mem_original _ _).mpr (by omega))
    have leaf (i : Nat) (hi : i % 16 = 8 ∧ i < 16*q) : Reaches (original q) 0 i :=
      .step root ((mem_original _ _).mpr (by omega)) (by omega)
        ((mem_original _ _).mpr (by omega))
    rcases (mem_core _ _).mp hv with h | h | h | h
    · exact h ▸ root
    · subst v
      exact .step root ((mem_original _ _).mpr (by omega)) (by decide)
        ((mem_original _ _).mpr (by omega))
    · subst v
      exact .step (leaf 8 (by omega)) ((mem_original _ _).mpr (by omega)) (by omega)
        ((mem_original _ _).mpr (by omega))
    · exact leaf v h

theorem private_witness {q h x y : Nat} (hh : h ∈ hiddenRow q)
    (hx : x ∈ core q) (hy : y ∈ core q) (hxy : x ≤ y) (hs : x+y = 2*h) :
    (2*h < 16*q ∧ x = 0 ∧ y = 2*h) ∨
    (16*q < 2*h ∧ x = 2*h-16*q ∧ y = 16*q) := by
  rw [mem_hiddenRow] at hh
  rw [mem_core] at hx hy
  omega

private theorem original_subset (q : Nat) : ∀ n ∈ original q, n ∈ enlarged q :=
  fun _ hn => List.mem_cons_of_mem 4 hn

private theorem hidden_path {q i : Nat} (hi : i < 2*q) :
    Reaches (original q) 4 (4 + 8*i) := by
  have hf (n : Nat) (h : n ∈ hiddenRow q) : 2*n ∈ original q :=
    mem_formalVertices.mp ((original_heights n q).mpr (Or.inr h))
  have at4 : Reaches (original q) 4 4 := .refl (hf _ ((mem_hiddenRow _ _).mpr (by omega)))
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases i with _ | i
    · simpa using at4
    rcases i with _ | k
    · exact .step at4 (hf _ ((mem_hiddenRow _ _).mpr (by omega))) (by decide)
        ((mem_original _ _).mpr (by omega))
    · exact .step (ih k (by omega) (by omega)) (hf _ ((mem_hiddenRow _ _).mpr (by omega)))
        (by omega) ((mem_original _ _).mpr (by omega))

theorem original_hidden_component {q : Nat} (hq : 0 < q) (v : Nat) :
    Reaches (original q) 4 v ↔ v ∈ hiddenRow q := by
  constructor
  · intro hr
    induction hr with
    | refl _ => exact (mem_hiddenRow _ _).mpr (by omega)
    | step _ hy _ he ih =>
      rcases (original_heights _ _).mp (mem_formalVertices.mpr hy) with hc | hh
      · exact False.elim (no_mixed_edge hc ih (by simpa [Nat.add_comm] using he))
      · exact hh
  · intro h
    have hh := (mem_hiddenRow _ _).mp h
    have e : v = 4+8*(v/8) := by omega
    rw [e]
    exact hidden_path (by omega)

theorem hidden_reachable_after {q i : Nat} (hi : i < 2*q) :
    Reaches (enlarged q) 0 (4 + 8*i) := by
  have root : Reaches (original q) 0 0 := .refl ((mem_original _ _).mpr (by omega))
  have h4 : 2*4 ∈ original q := (mem_original _ _).mpr (by omega)
  exact opens_component root (hidden_path hi) h4 (by decide)

theorem enlarged_component {q : Nat} (hq : 0 < q) (v : Nat) :
    Reaches (enlarged q) 0 v ↔ v ∈ formalVertices (enlarged q) := by
  constructor
  · exact fun h => mem_formalVertices.mpr h.formal
  · intro hv
    have old (x : Nat) (hx : x ∈ core q) :=
      ((original_component hq x).mpr hx).mono (original_subset q)
    rcases (enlarged_heights _ _).mp hv with h | h | h
    · subst v
      exact .step (old 8 ((mem_core _ _).mpr (by omega))) (by simp [enlarged]) (by decide)
        (original_subset _ _ ((mem_original _ _).mpr (by omega)))
    · exact old _ h
    · have hh := (mem_hiddenRow _ _).mp h
      have e : v = 4+8*(v/8) := by omega
      rw [e]
      exact hidden_reachable_after (by omega)

theorem largest_actual_count {q : Nat} (hq : 0 < q) :
    32*q+1 ∈ (enlarged q).map (1 + ·) ∧
    ∀ n ∈ (enlarged q).map (1 + ·), n ≤ 32*q+1 := by
  constructor
  · exact List.mem_map.mpr ⟨32*q, original_subset _ _ ((mem_original _ _).mpr (by omega)),
      by omega⟩
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
    simp only [enlarged, List.mem_cons, mem_original] at ha
    omega

/-- Primitivity, expressed by the universal property of a common divisor. -/
theorem primitive {q g : Nat} (hq : 0 < q) (hg : ∀ a ∈ original q, g ∣ a) : g = 1 := by
  have h := Nat.dvd_gcd (hg 5 ((mem_original _ _).mpr (by omega)))
    (hg 8 ((mem_original _ _).mpr (by omega)))
  have : g ∣ 1 := h
  exact Nat.eq_one_of_dvd_one this

/-! The covering tour is assembled from monotone lanes. A route records the
exact travel cost, every emitted label being allowed, and a possibly smaller
set of labels guaranteed to be collected. A lane gives routes in both
directions with the same guarantees. -/

private def Route (a : List Nat) (s t cost : Nat) (collects : Nat → Prop) : Prop :=
  ∃ ks, endpoint s ks = t ∧ length s ks = cost ∧ Valid a s ks ∧
    ∀ n, collects n → n ∈ emissions 0 s ks

private def Lane (a : List Nat) (s t : Nat) (collects : Nat → Prop) : Prop :=
  Route a s t (t-s) collects ∧ Route a t s (t-s) collects

private theorem length_append (s : Nat) (xs ys : List Nat) :
    length s (xs ++ ys) = length s xs + length (endpoint s xs) ys := by
  induction xs generalizing s with
  | nil => simp [length, endpoint]
  | cons x xs ih => simp [length, endpoint, ih, Nat.add_assoc]

private theorem joinRoutes {a s t u c d P Q} (r : Route a s t c P) (r' : Route a t u d Q) :
    Route a s u (c+d) (fun n => P n ∨ Q n) := by
  obtain ⟨xs, he, hl, hv, hc⟩ := r
  obtain ⟨ys, h'e, h'l, h'v, h'c⟩ := r'
  refine ⟨xs++ys, by rw [endpoint_append,he,h'e], by rw [length_append,he,hl,h'l],
    valid_append hv (by simpa only [he] using h'v), ?_⟩
  intro n hn
  rw [mem_emissions_append,he]
  exact hn.imp (hc n) (h'c n)

private theorem subroute {a s t c P Q} (r : Route a s t c P) (h : ∀ n, Q n → P n) :
    Route a s t c Q := by
  obtain ⟨ks, e, l, v, m⟩ := r
  exact ⟨ks, e, l, v, fun n hn => m n (h n hn)⟩

private theorem sublane {a s t P Q} (lane : Lane a s t P) (h : ∀ n, Q n → P n) :
    Lane a s t Q := ⟨subroute lane.1 h, subroute lane.2 h⟩

private theorem joinLanes {a s t u P Q} (hst : s ≤ t) (htu : t ≤ u)
    (p : Lane a s t P) (q : Lane a t u Q) : Lane a s u (fun n => P n ∨ Q n) := by
  constructor
  · have r := joinRoutes p.1 q.1
    rwa [show t-s+(u-t)=u-s by omega] at r
  · have r := joinRoutes q.2 p.2
    rw [show u-t+(t-s)=u-s by omega] at r
    exact subroute r (fun _ h => h.symm)

private theorem oneStep {a : List Nat} {s t : Nat}
    (hs : 2*s ∈ a) (ht : 2*t ∈ a) (he : s+t ∈ a) :
    Route a s t (distance s t) (fun n => n = 2*s ∨ n = s+t ∨ n = 2*t) := by
  refine ⟨[t], rfl, by simp [length], ?_, ?_⟩
  · intro n hn
    simp [emissions] at hn
    rcases hn with rfl | rfl | rfl <;> assumption
  · intro n hn
    simpa [emissions] using hn

private theorem edgeLane {a : List Nat} {s t : Nat} (hst : s ≤ t)
    (hs : 2*s ∈ a) (ht : 2*t ∈ a) (he : s+t ∈ a) :
    Lane a s t (fun n => n = 2*s ∨ n = s+t ∨ n = 2*t) := by
  constructor
  · have r := oneStep hs ht he
    rwa [show distance s t = t-s by unfold distance; omega] at r
  · have r := oneStep ht hs (show t+s ∈ a by simpa only [Nat.add_comm t s] using he)
    rw [show distance t s = t-s by unfold distance; omega] at r
    exact subroute r (fun n hn => by omega)

private def LaneLabels (b step k n : Nat) : Prop :=
  ∃ i, i ≤ k ∧ n = 2*(b+step*i)

private theorem arithmeticLane (a : List Nat) (b step k : Nat)
    (hv : ∀ i ≤ k, 2*(b+step*i) ∈ a)
    (he : ∀ i < k, (b+step*i)+(b+step*(i+1)) ∈ a) :
    Lane a b (b+step*k) (LaneLabels b step k) := by
  induction k with
  | zero =>
    have h : 2*b ∈ a := by simpa using hv 0 (by omega)
    have s := edgeLane (Nat.le_refl b) h h (show b+b ∈ a by simpa [Nat.two_mul] using h)
    simp only [Nat.mul_zero, Nat.add_zero]
    apply sublane s
    rintro n ⟨i, hi, e⟩
    have : i = 0 := by omega
    exact Or.inl (by simpa [this] using e)
  | succ k ih =>
    have p := ih (fun i hi => hv i (by omega)) (fun i hi => he i (by omega))
    have le : b+step*k ≤ b+step*(k+1) := by rw [Nat.mul_succ]; omega
    have e := edgeLane le (hv k (by omega)) (hv (k+1) (by omega)) (he k (by omega))
    apply sublane (joinLanes (by omega) le p e)
    rintro n ⟨i, hi, eq⟩
    by_cases h : i ≤ k
    · exact Or.inl ⟨i,h,eq⟩
    · have : i = k+1 := by omega
      exact Or.inr (Or.inr (Or.inr (this ▸ eq)))

private theorem mem_enlarged (n q : Nat) :
    n ∈ enlarged q ↔ n = 4 ∨ n = 5 ∨ n = 10 ∨ n = 0 ∨ n = 32*q ∨
      (n % 32 = 16 ∧ n < 32*q) ∨ (n % 16 = 8 ∧ n < 32*q) := by
  simp only [enlarged, List.mem_cons, mem_original]

private def CoreLabels (q b k n : Nat) := n = 0 ∨ n = 32*q ∨ LaneLabels b 32 k n

private theorem coreLane (q b k : Nat) (hb : b=8 ∨ b=24) (hk : b+32*k < 16*q) :
    Lane (enlarged q) 0 (16*q) (CoreLabels q b k) := by
  have hv (i : Nat) (hi : i ≤ k) : 2*(b+32*i) ∈ enlarged q :=
    (mem_enlarged _ _).mpr (by omega)
  have he (i : Nat) (hi : i < k) : (b+32*i)+(b+32*(i+1)) ∈ enlarged q :=
    (mem_enlarged _ _).mpr (by omega)
  have beg := edgeLane (Nat.zero_le b) ((mem_enlarged _ q).mpr (by omega))
    (show 2*b ∈ enlarged q by simpa using hv 0 (by omega))
    ((mem_enlarged _ q).mpr (by omega))
  have mid := arithmeticLane (enlarged q) b 32 k hv he
  have fin := edgeLane (show b+32*k ≤ 16*q by omega) (hv k (by omega))
    ((mem_enlarged _ q).mpr (by omega)) ((mem_enlarged _ q).mpr (by omega))
  apply sublane (joinLanes (by omega) (by omega) (joinLanes (by omega) (by omega) beg mid) fin)
  intro n hn
  rcases hn with h | h | h
  · exact Or.inl (Or.inl (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inl (Or.inr h)

private def RowLabels (q b n : Nat) := n=4 ∨ LaneLabels b 16 (q-1) n

private theorem rowLane (q b : Nat) (hq : 2 ≤ q) (hb : b=4 ∨ b=12) :
    Lane (enlarged q) 0 (16*q-4) (RowLabels q b) := by
  have hv (i : Nat) (hi : i ≤ q-1) : 2*(b+16*i) ∈ enlarged q :=
    (mem_enlarged _ _).mpr (by omega)
  have he (i : Nat) (hi : i < q-1) : (b+16*i)+(b+16*(i+1)) ∈ enlarged q :=
    (mem_enlarged _ _).mpr (by omega)
  have gate := edgeLane (show 0 ≤ 4 by omega) ((mem_enlarged _ q).mpr (by omega))
    ((mem_enlarged _ q).mpr (by omega)) ((mem_enlarged _ q).mpr (by omega))
  have beg := edgeLane (show 4 ≤ b by omega) ((mem_enlarged _ q).mpr (by omega))
    (show 2*b ∈ enlarged q by simpa using hv 0 (by omega)) ((mem_enlarged _ q).mpr (by omega))
  have mid := arithmeticLane (enlarged q) b 16 (q-1) hv he
  have fin := edgeLane (show b+16*(q-1) ≤ 16*q-4 by omega) (hv _ (by omega))
    ((mem_enlarged _ q).mpr (by omega)) ((mem_enlarged _ q).mpr (by omega))
  have first := joinLanes (by omega) (by omega) gate beg
  have inside := joinLanes (by omega) (by omega) first mid
  apply sublane (joinLanes (by omega) (by omega) inside fin)
  intro n hn
  rcases hn with h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by omega)))))
  · exact Or.inl (Or.inr h)

/-- The two monotone excursions and the pendant collect precisely the enlarged
normalized support, with one plus their cost equal to 64q+3. The conclusion
is about admissible walks and has no polynomial-realization hypothesis. -/
theorem post_insertion_tour (q : Nat) (hq : 2 ≤ q) :
    ∃ ks, OddAdmissible ks ∧ 1+length 0 ks = 64*q+3 ∧
      ∀ n, n ∈ emissions 0 0 ks ↔ n ∈ enlarged q := by
  have coreA := coreLane q 8 ((q-1)/2) (Or.inl rfl) (by omega)
  have coreB := coreLane q 24 ((q-2)/2) (Or.inr rfl) (by omega)
  have rowA := rowLane q 4 hq (Or.inl rfl)
  have rowB := rowLane q 12 hq (Or.inr rfl)
  have tip := edgeLane (show 0 ≤ 5 by omega) ((mem_enlarged _ q).mpr (by omega))
    ((mem_enlarged _ q).mpr (by omega)) ((mem_enlarged _ q).mpr (by omega))
  have coreTour := joinRoutes coreA.1 coreB.2
  have rowTour := joinRoutes rowA.1 rowB.2
  have tipTour := joinRoutes tip.1 tip.2
  obtain ⟨ks, hend, hlen, hvalid, hcover⟩ := joinRoutes tipTour (joinRoutes coreTour rowTour)
  refine ⟨ks, hend, by omega, fun n => ⟨hvalid n, ?_⟩⟩
  intro hn
  apply hcover n
  rcases (mem_enlarged n q).mp hn with h | h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (by omega))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (by omega))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl h))))
  · apply Or.inr ∘ Or.inl
    by_cases e : n%64 = 16
    · exact Or.inl (Or.inr (Or.inr ⟨n/64, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n/64, by omega, by omega⟩))
  · apply Or.inr ∘ Or.inr
    by_cases e : n%32 = 8
    · exact Or.inl (Or.inr ⟨n/32, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨n/32, by omega, by omega⟩)

theorem post_insertion_actual_tour (q : Nat) (hq : 2 ≤ q) :
    ∃ ks, OddAdmissible ks ∧ 1+length 0 ks = 64*q+3 ∧
      ∀ n, n ∈ emissions 1 0 ks ↔ n = 5 ∨ n ∈ (original q).map (1+·) := by
  obtain ⟨ks,he,hl,hs⟩ := post_insertion_tour q hq
  refine ⟨ks,he,hl,fun n => ?_⟩
  rw [emissions_shift]
  simp only [List.mem_map, hs, enlarged, List.mem_cons]
  constructor
  · rintro ⟨a,rfl | ha,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_,ha,rfl⟩
  · rintro (rfl | ⟨a,ha,rfl⟩)
    · exact ⟨4,Or.inl rfl,rfl⟩
    · exact ⟨a,Or.inr ha,rfl⟩

/-- Enter at six, return to one, and follow the translated odd tour.
This emits the even spectrum E(S,5) of Theorem 6.7. -/
theorem even_entry_tour (q : Nat) (hq : 2 ≤ q) :
    ∃ ks, EvenAdmissible ks ∧ 1+length 0 ks = 64*q+14 ∧
      ∀ n, n ∈ emissions 0 0 ks ↔ n = 0 ∨ n = 6 ∨ n ∈ (original q).map (2+·) := by
  obtain ⟨ks,he,hl,hs⟩ := post_insertion_actual_tour q hq
  have H : EvenAdmissible (liftWalk ks) := (lift_admissible ks).mpr he
  refine ⟨6 :: liftWalk ks, ⟨H.1, ?_⟩, ?_, ?_⟩
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · decide
    · exact H.2 _ hk
  · change 1 + (distance 0 6 + (distance 6 1 + length (0+1) (ks.map Nat.succ))) = _
    rw [length_succ]
    simp only [distance] at *
    omega
  · intro n
    change n ∈ 0 :: 6 :: 12 :: 7 :: emissions 0 (0+1) (ks.map Nat.succ) ↔ _
    rw [emissions_succ]
    simp only [List.mem_cons, List.mem_map, hs]
    have h5 : 5 ∈ original q := (mem_original _ _).mpr (by omega)
    have h10 : 10 ∈ original q := (mem_original _ _).mpr (by omega)
    constructor
    · rintro (h | h | rfl | rfl | ⟨m,hm,hn⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨10,h10,rfl⟩)
      · exact Or.inr (Or.inr ⟨5,h5,rfl⟩)
      · rcases hm with rfl | ⟨a,ha,hm⟩
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨a,ha,by omega⟩)
    · rintro (h | h | ⟨a,ha,hn⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1+a,Or.inr ⟨a,ha,rfl⟩,by omega⟩)))

end HiddenDegree.CollapseFamily
