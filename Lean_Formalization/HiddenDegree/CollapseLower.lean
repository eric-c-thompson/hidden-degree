import HiddenDegree.CollapseFamily
import HiddenDegree.WalkRealizability
import HiddenDegree.WalkLowerBound

/-! An arbitrary odd walk before insertion must pay for all 2q distinct
spokes, and for both directions of the pendant at 5. -/
namespace HiddenDegree.CollapseLower
open Walk FigureTwo CollapseFamily

private def spokeTags (q : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (16*n+8) :: (16*q+16*n+8) :: spokeTags q n

private theorem mem_spokeTags (q n a : Nat) :
    a ∈ spokeTags q n ↔ ∃ i < n, a = 16*i+8 ∨ a = 16*q+16*i+8 := by
  induction n with
  | zero => simp [spokeTags]
  | succ n ih =>
    simp only [spokeTags, List.mem_cons, ih]
    constructor
    · rintro (he | he | ⟨i,hi,e⟩)
      · exact ⟨n, by omega, Or.inl he⟩
      · exact ⟨n, by omega, Or.inr he⟩
      · exact ⟨i, by omega, e⟩
    · rintro ⟨i,hi,he⟩
      by_cases e : i = n
      · subst i
        omega
      · exact Or.inr (Or.inr ⟨i, by omega, he⟩)

private theorem spoke_nodup (q n : Nat) (hn : n ≤ q) : (spokeTags q n).Nodup := by
  induction n with
  | zero => simp [spokeTags]
  | succ n ih =>
    simp only [spokeTags, List.nodup_cons, List.mem_cons, not_or, mem_spokeTags]
    refine ⟨⟨by omega, ?_⟩, ⟨?_, ih (by omega)⟩⟩ <;>
      rintro ⟨i,hi,he⟩ <;> omega

private def tag (q x y : Nat) : Nat :=
  if y = 5 ∧ x ≠ 5 then 32*q+1 else if x = 5 ∧ y ≠ 5 then 32*q+2 else x+y

private def price (q a : Nat) : Nat :=
  if a = 32*q+1 ∨ a = 32*q+2 then 5
  else if a % 16 = 8 ∧ a < 32*q then if a < 16*q then a else 32*q-a
  else 0

private theorem sum_prices (q n : Nat) (hn : n ≤ q) :
    bill (price q) (spokeTags q n) = n * (16*q) := by
  induction n with
  | zero => simp [bill, spokeTags]
  | succ n ih =>
    have e : bill (price q) (spokeTags q (n+1)) =
        price q (16*n+8) + (price q (16*q+16*n+8) + bill (price q) (spokeTags q n)) := rfl
    rw [e, ih (by omega), Nat.succ_mul n (16*q)]
    have low : price q (16*n+8) = 16*n+8 := by
      unfold price
      split <;> try omega
      split <;> try omega
      split <;> omega
    have high : price q (16*q+16*n+8) = 16*q-(16*n+8) := by
      unfold price
      split <;> try omega
      split <;> try omega
      split <;> omega
    rw [low, high]
    omega

private theorem required_shape {q a : Nat} (ha : a ∈ spokeTags q q) :
    a % 16 = 8 ∧ a < 32*q := by
  obtain ⟨i,hi,he⟩ := (mem_spokeTags ..).mp ha
  omega

private theorem step_price {q x y : Nat} (hx : x ∈ core q) (hy : y ∈ core q)
    (allowed : x + y ∈ original q) : price q (tag q x y) ≤ distance x y := by
  rw [mem_core] at hx hy
  rw [mem_original] at allowed
  unfold tag
  split
  · simp [price, distance]
    omega
  · split
    · simp [price, distance]
      omega
    · unfold price distance
      split <;> try omega
      split <;> try omega
      split <;> omega

/-- The quadratic term and the two pendant crossings are compulsory for
every family member, including odd q. The odd-q parity correction is a
separate lower-bound problem. -/
theorem before_quadratic {q : Nat} (hq : 0 < q) (ks : List Nat)
    (closedWalk : OddAdmissible ks)
    (labels : ∀ n, n ∈ emissions 0 0 ks ↔ n ∈ original q) :
    16*q*q+10 ≤ length 0 ks := by
  have h0 : 0 ∈ original q := (mem_original ..).mpr (by omega)
  have path := walk_vertices_reachable ks
    (show Reaches (original q) 0 0 from .refl h0) (fun n => (labels n).mp)
  have core_v (x : Nat) (hx : x ∈ 0 :: ks) : x ∈ core q :=
    (original_component hq _).mp (path _ hx)
  have visit : 5 ∈ 0 :: ks := by
    obtain ⟨x,hx,y,hy,he⟩ := emission_representation 0 ks
      ((labels 5).mpr ((mem_original ..).mpr (Or.inl rfl)))
    have hx' := (mem_core ..).mp (core_v x hx)
    have hy' := (mem_core ..).mp (core_v y hy)
    have e : x = 5 ∨ y = 5 := by omega
    rcases e with rfl | rfl
    · exact hx
    · exact hy
  let required := (32*q+1) :: (32*q+2) :: spokeTags q q
  have nd : required.Nodup := by
    simp only [required, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨by omega, fun h => by have := required_shape h; omega⟩,
      fun h => by have := required_shape h; omega,spoke_nodup q q (by omega)⟩
  have coverage : ∀ a ∈ required, a ∈ tags (tag q) 0 ks := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact entered (by decide : 0 ≠ 5) visit (fun x hx => by simp [tag,hx])
    rcases List.mem_cons.mp ha with rfl | hsp
    · have hend : endpoint 0 ks ≠ 5 := by rw [show endpoint 0 ks = 0 from closedWalk]; decide
      exact departed hend visit (fun x hx => by simp [tag,hx])
    have shape := required_shape hsp
    apply tags_of_emission 0 ks ((labels a).mpr ((mem_original ..).mpr (by omega)))
    · intro x hx
      have hx' := (mem_core ..).mp (core_v x hx)
      omega
    · intro x hx y hy he
      have hx' := (mem_core ..).mp (core_v x hx)
      have hy' := (mem_core ..).mp (core_v y hy)
      simp only [tag]
      split <;> try omega
      split <;> omega
  have bound := cover_lower_bound (tag q) (price q) 0 ks required nd coverage
    (fun x y hs => by
      obtain ⟨hx,hy,ha⟩ := step_data 0 ks hs
      exact step_price (core_v _ hx) (core_v _ hy) ((labels _).mp ha))
  have total : bill (price q) required =
      price q (32*q+1) + (price q (32*q+2) + bill (price q) (spokeTags q q)) := rfl
  rw [total, sum_prices q q (by omega), Nat.mul_comm q (16*q)] at bound
  simp [price] at bound
  omega

end HiddenDegree.CollapseLower
