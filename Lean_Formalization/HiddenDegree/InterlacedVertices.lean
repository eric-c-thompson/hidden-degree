import HiddenDegree.InterlacedSums

/-! Pair-sum uniqueness, the extra formal half-sum, and exclusion of the
entry label for the final appendix path. -/
namespace HiddenDegree.InterlacedSums

def Vertex (n x : Nat) : Prop := (∃ i<n,x=low i) ∨ ∃ i<n,x=high n i
def extra (n : Nat) := (Q n+K n)/2

theorem unordered {f : Nat → Nat} (gap : ∀ {i j},i<j → 2*f i<f j)
    {a b i j : Nat} (h : f a+f b=f i+f j) :
    (a=i ∧ b=j) ∨ (a=j ∧ b=i) := by
  rcases le_total a b with ab|ba <;> rcases le_total i j with ij|ji
  · exact Or.inl (pairs gap ab ij h)
  · exact Or.inr (pairs gap ab ji (h.trans (Nat.add_comm (f i) (f j))))
  · exact Or.inr (And.symm (pairs gap ba ij ((Nat.add_comm (f b) (f a)).trans h)))
  · exact Or.inl (And.symm (pairs gap ba ji
      ((Nat.add_comm (f b) (f a)).trans (h.trans (Nat.add_comm (f i) (f j))))))

private theorem high_pair {n a b i j : Nat} (h : high n a+high n b=high n i+high n j) :
    (a=i ∧ b=j) ∨ (a=j ∧ b=i) := by
  unfold high at h
  have e : K n*3^a+K n*3^b=K n*3^i+K n*3^j := by omega
  rw [← Nat.mul_add,← Nat.mul_add] at e
  exact unordered (f := (3^·)) (fun gt => pow_gap gt)
    (Nat.eq_of_mul_eq_mul_left (by dsimp [K]; positivity) e)

theorem pair_unique {n x y a b} (hn : 2≤n) (hx : Vertex n x) (hy : Vertex n y)
    (ha : Vertex n a) (hb : Vertex n b) (eq : x+y=a+b) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have bounds := (gap_bands hn).2
  rcases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;> rcases hy with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;>
    rcases ha with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩ <;> rcases hb with ⟨l,hl,rfl⟩|⟨l,hl,rfl⟩
  all_goals have li := low_bound hi
  all_goals have lj := low_bound hj
  all_goals have lk := low_bound hk
  all_goals have ll := low_bound hl
  all_goals have ai := high_bound hi
  all_goals have aj := high_bound hj
  all_goals have ak := high_bound hk
  all_goals have al := high_bound hl
  all_goals try omega
  · rcases unordered low_gap eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · obtain ⟨rfl,rfl⟩ := mixed hi hk eq
    simp
  · obtain ⟨rfl,rfl⟩ := mixed hi hl (eq.trans (Nat.add_comm ..))
    simp
  · obtain ⟨rfl,rfl⟩ := mixed hj hk ((Nat.add_comm ..).trans eq)
    simp
  · obtain ⟨rfl,rfl⟩ := mixed hj hl ((Nat.add_comm ..).trans (eq.trans (Nat.add_comm ..)))
    simp
  · rcases high_pair eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem extra_facts (n : Nat) : 2*extra n=Q n+K n ∧ K n∣extra n := by
  have base : Odd (B n) := (show Odd (3:Nat) by decide).pow
  have odd : Odd ((B n)^2) := base.pow
  obtain ⟨j,hj⟩ := odd
  have eq : Q n+K n=2*(K n*(j+1)) := by rw [(radix n).2,hj]; ring
  simp [extra,eq]

theorem multiple_high (n i : Nat) : K n∣high n i :=
  dvd_add (by rw [(radix n).2]; exact dvd_mul_right ..) (dvd_mul_right ..)

theorem residue {n x} (v : Vertex n x ∨ x=extra n) :
    ∃ q a, x=K n*q+a ∧ a≤B n := by
  rcases v with (⟨i,hi,rfl⟩|⟨i,_,rfl⟩)|rfl
  · exact ⟨0,_,by simp,(low_bound hi).le⟩
  · obtain ⟨q,hq⟩ := multiple_high n i
    exact ⟨q,0,by simpa using hq,Nat.zero_le _⟩
  · obtain ⟨q,hq⟩ := (extra_facts n).2
    exact ⟨q,0,by simpa using hq,Nat.zero_le _⟩

theorem entry_excluded {n x y} (hx : Vertex n x ∨ x=extra n) (hy : Vertex n y ∨ y=extra n)
    (j : Nat) : x+y ≠ high n j-1 := by
  obtain ⟨q,a,ex,sa⟩ := residue hx
  obtain ⟨p,b,ey,sb⟩ := residue hy
  have hq : 0<Q n := Nat.pow_pos (by decide) ..
  have hb : 0<B n := Nat.pow_pos (by decide) ..
  have highPos : 0<high n j := by unfold high; omega
  intro e
  have d : K n ∣ K n*(q+p)+(a+b+1) := by
    convert multiple_high n j using 1
    rw [Nat.mul_add]
    omega
  have div : K n∣a+b+1 := (Nat.dvd_add_iff_right (dvd_mul_right (K n) (q+p))).mpr d
  have ge := Nat.le_of_dvd (by omega : 0<a+b+1) div
  have := (radix n).1
  omega

/-- The half-sum lies strictly between low and high vertices. Its sums with
path vertices are in the two gaps between legal pair-sum bands. -/
theorem extra_excluded {n x a b} (hn : 2≤n) (hx : Vertex n x) (ha : Vertex n a)
    (hb : Vertex n b) : extra n+x≠a+b := by
  have gap := (gap_bands hn).2
  have half := (extra_facts n).1
  rcases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;> rcases ha with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;>
    rcases hb with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩ <;>
    have a := low_bound hi <;> have b := low_bound hj <;> have c := low_bound hk <;>
    have e := high_bound hi <;> have f := high_bound hj <;> have g := high_bound hk <;> omega

end HiddenDegree.InterlacedSums
