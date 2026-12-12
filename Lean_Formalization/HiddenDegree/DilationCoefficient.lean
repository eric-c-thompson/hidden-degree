import HiddenDegree.Dilation

namespace HiddenDegree.Dilation
open Walk PolynomialConsequences PolynomialBounds PolynomialFibers Filter
noncomputable section

def peak (A : List Nat) := (actualOddLabels A).sup id
def degree (A : List Nat) (h : OddWalkRealizable A) := minimumDegree _ (odd_spectrum_realizable h)

theorem peak_scale {A : List Nat} (h : OddWalkRealizable A) (b : Nat) :
    peak (scale b A) = 1+b*A.toFinset.sup id ∧ peak A=1+A.toFinset.sup id := by
  have zero := ((root_component_criterion _).mp h).1
  have nonempty : A.toFinset.Nonempty := ⟨0,List.mem_toFinset.mpr zero⟩
  obtain ⟨v,hv,e⟩ := A.toFinset.exists_mem_eq_sup nonempty id
  have calcPeak (k : Nat) : peak (scale k A)=1+k*v := by
    apply le_antisymm (Finset.sup_le ?_)
    · apply Finset.le_sup (f := id)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k*v,List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩,rfl⟩)
    · intro n hn
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      have le := Finset.le_sup (f := id) (List.mem_toFinset.mpr ht)
      rw [e] at le
      exact Nat.add_le_add_left (Nat.mul_le_mul_left k le) 1
  rw [e]
  refine ⟨calcPeak b,?_⟩
  simpa [scale] using calcPeak 1

/-- For any sequence of realizable odd spectra at diverging actual maxima,
fixed positive dilation divides its quadratic degree coefficient by the dilation. -/
theorem coefficient_dilation (A : Nat → List Nat) (h : ∀ n,OddWalkRealizable (A n))
    {b : Nat} (pos : 0<b) {c : ℝ}
    (grow : Tendsto (fun n => (peak (A n) : ℝ)) atTop atTop)
    (coef : Tendsto (fun n => (degree (A n) (h n) : ℝ)/(peak (A n) : ℝ)^2) atTop (nhds c)) :
    Tendsto (fun n => (degree (scale b (A n)) (scaled_real (h n) pos) : ℝ)/
      (peak (scale b (A n)) : ℝ)^2) atTop (nhds (c/b)) := by
  let M (n : Nat) : ℝ := peak (A n)
  let D (n : Nat) : ℝ := degree (A n) (h n)
  let B : ℝ := b
  have bp : (0:ℝ)<B := by dsimp [B]; exact_mod_cast pos
  have inv : Tendsto (fun n => (M n)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp grow
  have num := (coef.const_mul B).add ((inv.pow 2).const_mul (1-B))
  have den := (tendsto_const_nhds (x := B)).add (inv.const_mul (1-B))
  have q := num.div (den.pow 2) (by simpa using (pow_ne_zero 2 bp.ne'))
  have limitEq : (B*c+(1-B)*0^2)/(B+(1-B)*0)^2=c/B := by
    field_simp [bp.ne']; ring
  rw [limitEq] at q
  apply q.congr'
  filter_upwards [grow.eventually (eventually_ge_atTop (1:ℝ))] with n mn
  have nz : M n ≠ 0 := by change 1≤M n at mn; linarith
  have peakEq := peak_scale (h n) b
  have pe : (peak (scale b (A n)) : ℝ) = B*M n+(1-B) := by
    change _ = (b:ℝ)*(peak (A n) : ℝ)+(1-b)
    rw [peakEq.1,peakEq.2]
    push_cast
    ring
  have dpos (L : List Nat) (hr : OddWalkRealizable L) : 1≤degree L hr := by
    apply label_le_minimumDegree
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨0,((root_component_criterion _).mp hr).1,rfl⟩)
  have scaled := degree_dilation (h n) pos
  change degree (scale b (A n)) (scaled_real (h n) pos) - 1 = b * (degree (A n) (h n) - 1) at scaled
  have de : (degree (scale b (A n)) (scaled_real (h n) pos) : ℝ) = B*D n+(1-B) := by
    have cast := congrArg (fun n : Nat => (n:ℝ)) scaled
    simp only [Nat.cast_mul,Nat.cast_sub (dpos _ _),Nat.cast_one] at cast
    change _ = (b:ℝ)*(degree (A n) (h n) : ℝ)+(1-b)
    linarith
  change (B*(D n/M n^2)+(1-B)*(M n)⁻¹^2)/(B+(1-B)*(M n)⁻¹)^2 = _
  rw [pe,de]
  have nz' : B+(1-B)*(M n)⁻¹ ≠ 0 := by
    intro bad
    have iden : (B+(1-B)*(M n)⁻¹)*M n=B*M n+(1-B) := by field_simp
    have pp := peakEq.1
    have one : (1:ℝ) ≤ peak (scale b (A n)) := by exact_mod_cast (show 1≤peak (scale b (A n)) by omega)
    rw [bad,zero_mul,← pe] at iden
    linarith
  have total : B*M n+(1-B) ≠ 0 := by
    rw [← pe,peakEq.1]; positivity
  field_simp [nz,nz',total]

end
end HiddenDegree.Dilation
