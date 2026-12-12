import HiddenDegree.GridPath
import HiddenDegree.Walk

namespace HiddenDegree.GridBands
open GridEncoding GridPath

def shifted (H : Nat) (f : Nat → Nat) (i : Nat) := 64*(f i + if i%2=1 then 10*H else 0)
def gridCode {m : Nat} (hp : 0<m) (d : Nat) (i : Nat) := encode (snake hp d i)
def center {m : Nat} (hp : 0<m) (d : Nat) := shifted (height d m) (gridCode hp d)

theorem band {H : Nat} {f : Nat → Nat} {i : Nat} (small : f i<H) :
    (i%2=0 ∧ shifted H f i<64*H) ∨
    (i%2=1 ∧ 640*H≤shifted H f i ∧ shifted H f i<704*H) := by
  unfold shifted; split <;> omega

theorem recover_sum {H : Nat} {f : Nat → Nat} {i j k l : Nat}
    (b₁ : f i<H) (b₂ : f j<H) (b₃ : f k<H) (b₄ : f l<H)
    (eq : shifted H f i+shifted H f j=shifted H f k+shifted H f l) :
    f i+f j=f k+f l ∧ i%2+j%2=k%2+l%2 := by
  unfold shifted at eq
  split_ifs at eq <;> omega

private theorem snake_injective {m d i j : Nat} (hp : 0<m) (hi : i<m^d) (hj : j<m^d)
    (e : snake hp d i=snake hp d j) : i=j :=
  congrArg Fin.val ((bijection hp d).injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) e)

theorem unique_double {m d i j k : Nat} (hm : 2≤m) (hi : i<m^d) (hj : j<m^d) (hk : k<m^d)
    (eq : center (by omega : 0<m) d i+center (by omega : 0<m) d j=2*center (by omega : 0<m) d k) :
    i=k ∧ j=k := by
  let hp : 0<m := by omega
  have small (l) : gridCode hp d l<height d m := encode_lt hm _
  rw [two_mul] at eq
  have e := (recover_sum (small _) (small _) (small _) (small _) eq).1
  obtain ⟨a,b⟩ := doubled_unique hm (by simpa only [two_mul] using e)
  exact ⟨snake_injective hp hi hk a,snake_injective hp hj hk b⟩

theorem unique_adjacent {m d i j k : Nat} (hm : 2≤m) (hi : i<m^d) (hj : j<m^d) (hk : k+1<m^d)
    (eq : center (by omega : 0<m) d i+center (by omega : 0<m) d j=
      center (by omega : 0<m) d k+center (by omega : 0<m) d (k+1)) :
    (i=k ∧ j=k+1) ∨ (j=k ∧ i=k+1) := by
  let hp : 0<m := by omega
  have small (l) : gridCode hp d l<height d m := encode_lt hm _
  have e := (recover_sum (small _) (small _) (small _) (small _) eq).1
  rcases adjacent_unique hm (unit_steps hp d k hk) e with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨snake_injective hp hi (by omega) a,snake_injective hp hj hk b⟩
  · exact Or.inr ⟨snake_injective hp hj (by omega) b,snake_injective hp hi hk a⟩

theorem center_zero {m : Nat} (hp : 0<m) (d : Nat) : center hp d 0=0 := by
  simp [center,shifted,gridCode,encode_formula,normSq,origin]

theorem travel_step {H : Nat} {f : Nat → Nat} {i : Nat} (b : f i<H) (c : f (i+1)<H) :
    64*(10*H-H) ≤ Walk.distance (shifted H f i) (shifted H f (i+1)) := by
  obtain a | a := band b <;> obtain e | e := band c <;> unfold Walk.distance <;> omega

def length (v : Nat → Nat) (n : Nat) := ∑ i∈Finset.range n,Walk.distance (v i) (v (i+1))

theorem travel {n H : Nat} {f : Nat → Nat} (small : ∀ i≤n,f i<H) :
    64*(10*H-H)*n ≤ length (shifted H f) n := by
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    travel_step (small i (Finset.mem_range.mp hi).le) (small _ (Finset.mem_range.mp hi)))
  simpa [length,mul_comm n] using h

theorem middle_band {H : Nat} {f : Nat → Nat} {i : Nat} (b : f i<H) (c : f (i+1)<H) :
    320*H≤(shifted H f i+shifted H f (i+1))/2 ∧
      (shifted H f i+shifted H f (i+1))/2≤384*H := by
  obtain a | a := band b <;> obtain e | e := band c <;> omega

/-- A consecutive midpoint cannot connect to an intended vertex by an
allowed sum, whose three possible bands include the offsets of the doubles. -/
theorem mixed_bands {H mid x s : Nat} (pos : 0<H) (middle : 320*H≤mid ∧ mid≤384*H)
    (vertex : x≤64*H+4 ∨ (640*H≤x+4 ∧ x≤704*H+4))
    (label : s≤128*H+8 ∨ (640*H≤s+8 ∧ s≤768*H+8) ∨ (1280*H≤s+8 ∧ s≤1408*H+8)) :
    mid+x ≠ s := by omega

end HiddenDegree.GridBands
