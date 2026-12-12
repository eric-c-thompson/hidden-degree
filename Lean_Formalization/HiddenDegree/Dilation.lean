import HiddenDegree.PolynomialConsequences

/-! Exact positive-integer dilation of normalized odd spectra. -/
namespace HiddenDegree.Dilation
open Walk PolynomialConsequences PolynomialBounds PolynomialFibers
noncomputable section

def scale (b : Nat) (xs : List Nat) := xs.map (b*·)

theorem emissions_scale (b h : Nat) (xs : List Nat) :
    emissions 0 (b*h) (scale b xs) = scale b (emissions 0 h xs) := by
  induction xs generalizing h with
  | nil => simp [emissions,scale]; ring
  | cons y ys ih =>
    change _ :: _ :: emissions 0 (b*y) (scale b ys) = _ :: _ :: scale b (emissions 0 y ys)
    rw [ih]
    simp only [List.cons.injEq,Nat.zero_add]
    exact ⟨by ring,by ring,trivial⟩

theorem length_scale (b h : Nat) (xs : List Nat) : length (b*h) (scale b xs) = b*length h xs := by
  induction xs generalizing h with
  | nil => simp [scale,length]
  | cons k ks ih =>
    change distance (b*h) (b*k) + length (b*k) (scale b ks) = b*(distance h k+length k ks)
    rw [ih,Nat.mul_add]
    simp [distance,Nat.mul_sub,Nat.mul_add]

theorem endpoint_scale (b h : Nat) (xs : List Nat) : endpoint (b*h) (scale b xs) = b*endpoint h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons k ks ih => exact ih k

theorem scaled_vertices {b h : Nat} (divides : b∣h) (xs : List Nat)
    (sums : ∀ n∈emissions 0 h xs,b∣n) : ∀ x∈h::xs,b∣x := by
  induction xs generalizing h with
  | nil => simpa using divides
  | cons k ks ih =>
    have step := sums (h+k) (by simp [emissions])
    have tail := ih ((Nat.dvd_add_iff_right divides).mpr step) (fun n hn => sums n (by simp [emissions,hn]))
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun e => e ▸ divides) (tail x)

private theorem scale_support {b : Nat} (pos : 0<b) (A ks : List Nat) :
    (∀ n,n∈emissions 0 0 (scale b ks) ↔ n∈scale b A) ↔
    (∀ n,n∈emissions 0 0 ks ↔ n∈A) := by
  have eq := emissions_scale b 0 ks
  rw [Nat.mul_zero] at eq
  rw [eq]
  constructor
  · intro h n
    have eq := h (b*n)
    simpa [scale,Nat.ne_of_gt pos] using eq
  · intro h n
    simp [scale,h]

theorem scale_representative {b : Nat} (pos : 0<b) {A xs : List Nat}
    (rep : ∀ n,n∈emissions 0 0 xs ↔ n∈scale b A) :
    ∃ ks, scale b ks=xs ∧ (∀ n,n∈emissions 0 0 ks ↔ n∈A) := by
  have every := scaled_vertices (b := b) (h := 0) (dvd_zero _) xs (by
    intro n hn
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ((rep n).mp hn)
    exact dvd_mul_right ..)
  let ks := xs.map (·/b)
  have back : scale b ks=xs := by
    rw [scale,List.map_map]
    calc _ = xs.map id := List.map_congr_left fun a ha =>
               Nat.mul_div_cancel' (every a (List.mem_cons_of_mem _ ha))
         _ = _ := List.map_id _
  exact ⟨ks,back,(scale_support pos A ks).mp (back ▸ rep)⟩

theorem scaled_real {A : List Nat} (h : OddWalkRealizable A) {b : Nat} (pos : 0<b) :
    OddWalkRealizable (scale b A) := by
  obtain ⟨ks,adm,supp⟩ := h
  have last := endpoint_scale b 0 ks
  change endpoint 0 ks=0 at adm
  refine ⟨scale b ks,?_,(scale_support pos _ _).mpr supp⟩
  simpa [OddAdmissible,adm] using last

theorem degree_dilation {A : List Nat} (h : OddWalkRealizable A) {b : Nat} (pos : 0<b) :
    minimumDegree (actualOddLabels (scale b A)) (odd_spectrum_realizable (scaled_real h pos)) - 1 =
      b*(minimumDegree (actualOddLabels A) (odd_spectrum_realizable h) - 1) := by
  rw [odd_minimum_degree (scaled_real h pos),odd_minimum_degree h]
  obtain ⟨ks,adm,degree,supp⟩ := CollapseComparison.minimum_attained h
  obtain ⟨ts,closed,scaled,labels⟩ := CollapseComparison.minimum_attained (scaled_real h pos)
  obtain ⟨ls,back,original⟩ := scale_representative pos labels
  have stop := endpoint_scale b 0 ls
  have stop' := endpoint_scale b 0 ks
  change endpoint 0 ks=0 at adm
  change endpoint 0 ts=0 at closed
  simp only [Nat.mul_zero,back,closed] at stop
  have lsEnd : endpoint 0 ls=0 := by
    rcases Nat.mul_eq_zero.mp stop.symm with bad | good <;> omega
  have up : 1+length 0 (scale b ks) ∈ CollapseComparison.walkCosts (scale b A) :=
    ⟨_,(by simpa [OddAdmissible,adm] using stop'),rfl,(scale_support pos _ _).mpr supp⟩
  have low : 1+length 0 ls ∈ CollapseComparison.walkCosts A := ⟨_,lsEnd,rfl,original⟩
  have ub := Nat.sInf_le up
  have lb := Nat.sInf_le low
  change CollapseComparison.minimum _ (scaled_real h pos) ≤ _ at ub
  change CollapseComparison.minimum A h ≤ _ at lb
  have cost := length_scale b 0 ks
  have cost' := length_scale b 0 ls
  simp only [Nat.mul_zero,back] at cost cost'
  have eq : CollapseComparison.minimum A h - 1=length 0 ks := by omega
  rw [eq]
  have lo := Nat.mul_le_mul_left b (show length 0 ks ≤ length 0 ls by omega)
  omega

end
end HiddenDegree.Dilation
