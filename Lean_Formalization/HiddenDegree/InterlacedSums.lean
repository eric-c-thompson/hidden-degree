import HiddenDegree.GridBands

/-! Arithmetic of the two bands in the final appendix family. -/
namespace HiddenDegree.InterlacedSums

def B (n : Nat) := 3^n
def K (n : Nat) := 3^(n+3)
def Q (n : Nat) := 3^(3*n+3)
def low (i : Nat) := if i=0 then 0 else 3^i
def high (n i : Nat) := Q n + K n * 3^i

theorem radix (n : Nat) : K n=27*B n ∧ Q n=K n*B n^2 := by
  constructor
  · simp [K,B,pow_add,Nat.mul_comm]
  · change 3^(3*n+3)=3^(n+3)*(3^n)^2
    rw [← pow_mul,← pow_add]
    congr 1
    omega

theorem pow_gap {i j : Nat} (lt : i<j) : 2*3^i<3^j := by
  have h := Nat.pow_le_pow_right (by decide : 0<3) (Nat.succ_le_of_lt lt)
  rw [pow_succ] at h
  have p := Nat.pow_pos (by decide : 0<3) (n := i)
  omega

theorem low_gap {i j : Nat} (lt : i<j) : 2*low i<low j := by
  have jpos : j≠0 := by omega
  simp only [low,if_neg jpos]
  split
  · have := Nat.pow_pos (by decide : 0<3) (n := j)
    omega
  · exact pow_gap lt

theorem pairs {f : Nat → Nat} (gap : ∀ {i j},i<j → 2*f i<f j)
    {i j k l : Nat} (a : i≤j) (b : k≤l) (eq : f i+f j=f k+f l) : i=k ∧ j=l := by
  have mono : StrictMono f := fun i j h => by have := gap h; omega
  have fj := mono.monotone a
  have fl := mono.monotone b
  have same : j=l := by
    rcases lt_trichotomy j l with hj|hj|hj
    · have := gap hj; omega
    · exact hj
    · have := gap hj; omega
  exact ⟨mono.injective (by simpa [same] using eq),same⟩

theorem low_bound {n i : Nat} (hi : i<n) : low i<B n := by
  have h := pow_gap hi
  simp only [low,B]
  split <;> omega

theorem gap_bands {n : Nat} (hn : 2≤n) :
    2*B n<Q n ∧ 4*(K n*B n+B n+K n)<Q n := by
  obtain ⟨k,q⟩ := radix n
  have b : 9≤B n := Nat.pow_le_pow_right (by decide : 0<3) hn
  rw [q,k]
  constructor <;> nlinarith [Nat.zero_le ((B n-9)^2),Nat.mul_le_mul_left ((B n)^2) b,
    Nat.mul_le_mul_left (B n) b]

theorem mixed {n i j a b : Nat} (hi : i<n) (ha : a<n)
    (eq : low i + high n j=low a+high n b) : i=a ∧ j=b := by
  have kb := (radix n).1
  have li := low_bound hi
  have la := low_bound ha
  have small₁ : low i<K n := by omega
  have small₂ : low a<K n := by omega
  unfold high at eq
  have e : low i + K n*3^j = low a+K n*3^b := by omega
  have rem := congrArg (· % K n) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small₁,Nat.mod_eq_of_lt small₂] at rem
  have strictLow : StrictMono low := fun i j lt => by have := low_gap lt; omega
  have pos : 0<K n := Nat.pow_pos (by decide) ..
  have powers := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel (rem ▸ e))
  exact ⟨strictLow.injective rem,(Nat.pow_right_injective (by decide : 1<3)) powers⟩

theorem high_bound {n i : Nat} (hi : i<n) :
    Q n ≤ high n i ∧ high n i ≤ Q n+K n*B n := by
  have b : 3^i ≤ B n := Nat.pow_le_pow_right (by decide) hi.le
  exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _⟩

end HiddenDegree.InterlacedSums
