import HiddenDegree.WalkRealizability

/-! The two fixed spectra in the computer-assisted finite extremum theorem.
The lower bound checker proves a Bellman inequality at every legal step
and at every possible pattern of four recorded labels. The integer tables
are certificates; the soundness proof applies to walks of arbitrary length. -/
namespace HiddenDegree.ExtremalWitnesses
open Walk

private structure Wanted where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

private structure Flags where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
deriving DecidableEq

private def index (m : Flags) : Nat :=
  m.a.toNat + 2 * m.b.toNat + 4 * m.c.toNat + 8 * m.d.toNat

private def fingerprint (w : Wanted) (xs : List Nat) : Flags :=
  ⟨xs.contains w.a, xs.contains w.b, xs.contains w.c, xs.contains w.d⟩

private def mark (w : Wanted) (n : Nat) (m : Flags) : Flags :=
  ⟨w.a == n || m.a, w.b == n || m.b, w.c == n || m.c, w.d == n || m.d⟩

private theorem fingerprint_cons (w : Wanted) (x : Nat) (xs : List Nat) :
    fingerprint w (x :: xs) = mark w x (fingerprint w xs) := by
  simp only [fingerprint, mark, List.contains_cons]

private def choices : List Flags :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].flatMap fun c => [false,true].map fun d => ⟨a,b,c,d⟩

private theorem mem_choices (m : Flags) : m ∈ choices := by
  rcases m with ⟨_|_, _|_, _|_, _|_⟩ <;> decide

private def checker (a : List Nat) (dest : Nat) (w : Wanted)
    (pot : Nat → Flags → Nat) : Bool :=
  (pot dest (fingerprint w [2 * dest]) == 0) &&
  (formalVertices a).all (fun h => (formalVertices a).all (fun k =>
    if h + k ∈ a ∧ (dest = 0 ∨ 0 < k) then
      choices.all fun m => decide
        (pot h (mark w (2 * h) (mark w (h + k) m)) ≤ distance h k + pot k m)
    else true))

private theorem checker_sound {a : List Nat} {dest : Nat} {w : Wanted}
    {pot : Nat → Flags → Nat} (ok : checker a dest w pot = true) (h : Nat) (ks : List Nat)
    (terminal : endpoint h ks = dest) (inside : Valid a h ks)
    (positive : ∀ k ∈ ks, dest = 0 ∨ 0 < k) :
    pot h (fingerprint w (emissions 0 h ks)) ≤ length h ks := by
  obtain ⟨boundary,check⟩ := Bool.and_eq_true_iff.mp ok
  induction ks generalizing h with
  | nil =>
    change h = dest at terminal
    subst h
    simp [emissions, length, beq_iff_eq.mp boundary]
  | cons k ks ih =>
    have hk : Valid a k ks := fun n hn => inside n (by simp [emissions, hn])
    have xformal := mem_formalVertices.mpr (inside _ (by simp [emissions] : 2*h ∈ emissions 0 h (k :: ks)))
    have yformal := mem_formalVertices.mpr (hk _ (by simpa using vertex_emission 0 k ks))
    have hsum : h + k ∈ a := inside _ (by simp [emissions])
    have hallowed : h + k ∈ a ∧ (dest = 0 ∨ 0 < k) := ⟨hsum, positive k (by simp)⟩
    have pair := List.all_eq_true.mp (List.all_eq_true.mp check h xformal) k yformal
    simp only [if_pos hallowed] at pair
    have one := of_decide_eq_true (List.all_eq_true.mp pair _ (mem_choices (fingerprint w (emissions 0 k ks))))
    have rest := ih k terminal hk (fun j hj => positive j (List.mem_cons_of_mem _ hj))
    simp only [length, emissions, Nat.zero_add, fingerprint_cons]
    exact Nat.le_trans one (Nat.add_le_add_left rest _)

def oddCounts : List Nat := [1,3,6,7,9,10,12,17,19,23,25]
def evenCounts : List Nat := [0,2,4,7,8,13,14,17,18,24,26]
private def oddLabels : List Nat := oddCounts.map (· - 1)
private def oddWanted : Wanted := ⟨6,18,22,24⟩
private def evenWanted : Wanted := ⟨7,4,18,0⟩

private def oddTable : Nat → List Nat
  | 0 => [0,26,18,44,22,48,40,66,52,62,70,80,74,84,92,102]
  | 1 => [15,25,33,43,37,47,55,65,37,47,55,65,59,69,77,87]
  | 3 => [200,13,200,31,200,35,200,53,200,49,200,67,200,71,200,89]
  | 4 => [18,28,36,46,40,50,58,68,34,44,52,62,56,66,74,84]
  | 8 => [8,18,26,36,30,40,48,58,44,54,62,72,66,76,84,94]
  | 9 => [200,200,9,35,200,200,31,57,200,200,61,71,200,200,83,93]
  | 11 => [200,200,200,200,11,37,29,55,200,200,200,200,63,73,81,91]
  | 12 => [200,200,200,200,200,200,200,200,26,36,44,54,48,58,66,76]
  | _ => []

private def evenTable : Nat → List Nat
  | 0 => [200,200,200,200,200,200,200,200,25,13,23,55,53,65,35,107]
  | 1 => [0,200,42,200,52,200,94,200,200,200,200,200,200,200,200,200]
  | 2 => [200,200,21,200,200,200,73,200,200,200,200,200,200,200,200,200]
  | 4 => [21,200,63,200,31,200,73,200,200,200,200,200,200,200,200,200]
  | 7 => [6,200,48,200,58,200,100,200,200,200,200,200,200,200,200,200]
  | 9 => [200,200,200,200,26,200,68,200,200,200,200,200,200,200,200,200]
  | 12 => [11,200,31,200,63,200,83,200,200,200,200,200,200,200,200,200]
  | 13 => [12,200,54,200,40,200,82,200,200,200,200,200,200,200,200,200]
  | _ => []

private def potential (table : Nat → List Nat) (h : Nat) (m : Flags) : Nat :=
  (table h)[index m]?.getD 0

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem odd_ok : checker oddLabels 0 oddWanted (potential oddTable) = true := by decide
private theorem even_ok : checker evenCounts 1 evenWanted (potential evenTable) = true := by decide

private theorem fingerprint_congr {w : Wanted} {xs ys : List Nat}
    (he : ∀ a, a ∈ xs ↔ a ∈ ys) : fingerprint w xs = fingerprint w ys := by
  have hb (n : Nat) : xs.contains n = ys.contains n := by
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using he n
  simp only [fingerprint, hb]

def oddTour : List Nat := [9,0,11,0,8,3,8,1,4,12,4,1,8,0]
def evenTour : List Nat := [7,1,12,2,12,1,13,4,9,4,13,1]

theorem odd_witness :
    OddAdmissible oddTour ∧ (∀ n, n ∈ emissions 1 0 oddTour ↔ n ∈ oddCounts) ∧
    1 + length 0 oddTour = 103 := by
  exact ⟨rfl, sameSupport_iff.mp (by decide), by decide⟩

theorem even_witness :
    EvenAdmissible evenTour ∧ (∀ n, n ∈ emissions 0 0 evenTour ↔ n ∈ evenCounts) ∧
    1 + length 0 evenTour = 108 := by
  refine ⟨⟨rfl, ?_⟩, sameSupport_iff.mp (by decide), by decide⟩
  have hp : evenTour.all (fun n => decide (0 < n)) = true := by decide
  exact fun n hn => of_decide_eq_true (List.all_eq_true.mp hp n hn)

theorem odd_optimal (ks : List Nat) (endAt : OddAdmissible ks)
    (full : ∀ n, n ∈ emissions 1 0 ks ↔ n ∈ oddCounts) : 103 ≤ 1 + length 0 ks := by
  have rel : ∀ n, n ∈ oddLabels ↔ 1 + n ∈ oddCounts := by
    have h : oddLabels.map (1 + ·) = oddCounts := by decide
    intro n
    rw [← h]
    simp
  have actual (n : Nat) : 1 + n ∈ emissions 1 0 ks ↔ n ∈ emissions 0 0 ks := by
    rw [emissions_shift]
    simp
  have labels (n : Nat) : n ∈ emissions 0 0 ks ↔ n ∈ oddLabels :=
    (actual n).symm.trans ((full _).trans (rel n).symm)
  have bound := checker_sound odd_ok 0 ks endAt (fun n => (labels n).mp)
    (fun _ _ => Or.inl rfl)
  rw [fingerprint_congr labels] at bound
  have hvalue : potential oddTable 0 (fingerprint oddWanted oddLabels) = 102 := by decide
  omega

theorem even_optimal (ks : List Nat) (adm : EvenAdmissible ks)
    (full : ∀ n, n ∈ emissions 0 0 ks ↔ n ∈ evenCounts) : 108 ≤ 1 + length 0 ks := by
  have bound := checker_sound even_ok 0 ks adm.1 (fun n => (full n).mp)
    (fun k hk => Or.inr (adm.2 k hk))
  rw [fingerprint_congr full] at bound
  have hvalue : potential evenTable 0 (fingerprint evenWanted evenCounts) = 107 := by decide
  omega

/-- Check a lower bound for every even walk with the prescribed spectrum.
The four marked labels and the table are certificate data. -/
def evenCertificate (a : List Nat) (p q r s bound : Nat) (table : Nat → List Nat) : Bool :=
  let marks : Wanted := ⟨p,q,r,s⟩
  checker a 1 marks (potential table) && decide (bound ≤ potential table 0 (fingerprint marks a))

theorem evenCertificate_sound {a : List Nat} {p q r s bound : Nat} {table : Nat → List Nat}
    (ok : evenCertificate a p q r s bound table = true) {ks : List Nat} (adm : EvenAdmissible ks)
    (full : ∀ n,n∈emissions 0 0 ks ↔ n∈a) : bound ≤ length 0 ks := by
  obtain ⟨checks,cost⟩ := Bool.and_eq_true_iff.mp ok
  have lower := checker_sound checks 0 ks adm.1 (fun n => (full n).mp) (fun k hk => Or.inr (adm.2 k hk))
  rw [fingerprint_congr full] at lower
  exact Nat.le_trans (of_decide_eq_true cost) lower

end HiddenDegree.ExtremalWitnesses
