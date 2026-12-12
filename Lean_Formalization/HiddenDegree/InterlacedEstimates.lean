import HiddenDegree.InterlacedDegrees
namespace HiddenDegree.InterlacedSums
open Walk PathCoverTravel PolynomialBounds Filter
noncomputable section

theorem vertex_upper {n x} (hn : 2≤n) (hx : Vertex n x) : x≤u n := by
  rcases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · have lo := low_bound hi
    have := (gap_bands hn).1
    unfold u high; omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left (K n)
      (Nat.pow_le_pow_right (by decide : 0<3) (show i≤n-1 by omega))) _

def M (n : Nat) := 1+2*u n

theorem cap {n} (hn : 2≤n) :
    IsGreatest (↑(actualOddLabels (A n)) : Set Nat) (M n) := by
  have here := (entry_reachable hn).formal
  have mem (s : Nat) : s∈actualOddLabels (A n) ↔ ∃ a∈A n,1+a=s := by
    simp [actualOddLabels,List.mem_map]
  refine ⟨(mem _).mpr ⟨_,here,rfl⟩,?_⟩
  intro s hs
  obtain ⟨a,ha,eq⟩ := (mem _).mp hs
  obtain ⟨x,y,hx,hy,e⟩ := represents hn ha
  have := vertex_upper hn hx
  have := vertex_upper hn hy
  unfold M; omega

theorem steps {n k} (hn : 2≤n) (hk : k<last n) :
    Q n ≤ distance (z n k) (z n (k+1))+B n ∧
    distance (z n k) (z n (k+1)) ≤ Q n+K n*B n := by
  have a : k/2<n := by unfold last at hk; omega
  have b : (k+1)/2<n := by unfold last at hk; omega
  have li := low_bound a; have lj := low_bound b
  have hi := high_bound a; have hj := high_bound b
  have gap := (gap_bands hn).1
  unfold z distance
  split_ifs <;> omega

theorem bounds {n} (hn : 2≤n) :
    Q n≤u n ∧ u n≤Q n+K n*B n ∧
    last n*Q n≤L n+last n*B n ∧ L n≤last n*(Q n+K n*B n) := by
  have hu := high_bound (n := n) (i := n-1) (by omega)
  refine ⟨hu.1,hu.2,?_,?_⟩
  · have sum := Finset.sum_le_sum (s := Finset.range (last n)) (fun i hi =>
      (steps hn (Finset.mem_range.mp hi)).1)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,L,GridBands.length]
      using sum
  · have sum := Finset.sum_le_sum (s := Finset.range (last n)) (fun i hi =>
      (steps hn (Finset.mem_range.mp hi)).2)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,L,GridBands.length] using sum

/-- Integer envelopes give relative errors for both quantities via the same
geometric factor 1/B. -/
theorem relative_bounds {n} (hn : 2≤n) :
    (1:ℝ) ≤ (u n:ℝ)/Q n ∧ (u n:ℝ)/Q n≤1+(B n:ℝ)⁻¹ ∧
    1-(B n:ℝ)⁻¹ ≤ (L n:ℝ)/((last n:ℝ)*Q n) ∧
    (L n:ℝ)/((last n:ℝ)*Q n) ≤ 1+(B n:ℝ)⁻¹ := by
  obtain ⟨e,eu,el,eL⟩ := bounds hn
  have q : (0:ℝ)<Q n := by exact_mod_cast (Nat.pow_pos (by decide : 0<3) (n := 3*n+3))
  have b : (0:ℝ)<B n := by exact_mod_cast (Nat.pow_pos (by decide : 0<3) (n := n))
  have t : (0:ℝ)<last n := by exact_mod_cast (show 0<last n by unfold last; omega)
  have k : (1:ℝ)≤K n := by exact_mod_cast (show 1≤K n from Nat.pow_pos (by decide) ..)
  have eq : (Q n:ℝ)=(K n:ℝ)*(B n:ℝ)^2 := by exact_mod_cast (radix n).2
  have factor : (B n:ℝ)⁻¹*(Q n:ℝ)=K n*(B n:ℝ) := by rw [eq]; field_simp
  have eq' : (B n:ℝ)⁻¹*((last n:ℝ)*Q n)=(last n:ℝ)*(K n* (B n:ℝ)) := by
    rw [← factor]; ring
  have ratio : (last n:ℝ)*(B n:ℝ)≤(last n:ℝ)*(K n*(B n:ℝ)) :=
    mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right k b.le) t.le
  have e' : (Q n:ℝ)≤u n := by exact_mod_cast e
  have eu' : (u n:ℝ)≤Q n+(K n:ℝ)*B n := by exact_mod_cast eu
  have el' : (last n:ℝ)*Q n≤L n+(last n:ℝ)*B n := by exact_mod_cast el
  have eL' : (L n:ℝ)≤(last n:ℝ)*((Q n:ℝ)+(K n:ℝ)*B n) := by exact_mod_cast eL
  have tq := mul_pos t q
  refine ⟨(le_div_iff₀ q).mpr (by simpa), (div_le_iff₀ q).mpr ?_,
    (le_div_iff₀ tq).mpr ?_, (div_le_iff₀ tq).mpr ?_⟩
  · simpa [add_mul,factor] using eu'
  · rw [sub_mul,one_mul,eq']; linarith
  · rw [add_mul,one_mul,eq']; linarith only [le_trans eL' (le_of_eq (mul_add ..))]

end
end HiddenDegree.InterlacedSums
