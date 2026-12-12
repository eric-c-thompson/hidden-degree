import HiddenDegree.InterlacedLimits
namespace HiddenDegree.InterlacedSums
open Walk PathCoverTravel PolynomialBounds EvenShadow PositiveDefect Filter
noncomputable section

theorem extra_outside {n} (hn : 2≤n) : ¬Vertex n (extra n) := by
  intro h
  exact extra_excluded hn h h h rfl

theorem edges {n i j} (hn : 2≤n) (hi : i≤last n) (hj : j≤last n) :
    z n i+z n j∈A n ↔ i=j ∨ i+1=j ∨ j+1=i := by
  refine ⟨(path hn).adjacent i hi j hj,?_⟩
  rintro (rfl|rfl|e)
  · exact (PathCoverTravel.mem_labels ..).mpr (Or.inl ⟨i,hi,by omega⟩)
  · exact (PathCoverTravel.mem_labels ..).mpr (Or.inr ⟨i,hj,rfl⟩)
  · subst i
    exact (PathCoverTravel.mem_labels ..).mpr (Or.inr ⟨j,hi,Nat.add_comm ..⟩)

/-- Every traversal with exactly the internal labels visits every vertex,
even when it starts away from the root. -/
theorem compulsory_vertices {n start xs} (hn : 2≤n) (entry : Reaches (A n) 0 start)
    (support : ∀ a,a∈emissions 0 start xs ↔ a∈A n) (i) (hi : i≤last n) : z n i∈start::xs := by
  have v := vertex_index hn hi
  have doubled := (formal hn).mpr (Or.inl v)
  obtain ⟨x,hx,y,hy,eq⟩ := emission_representation start xs ((support _).mpr doubled)
  have reached := walk_vertices_reachable xs entry fun a ha => (support a).mp ha
  have rx := (component hn).mp (reached x hx)
  have ry := (component hn).mp (reached y hy)
  rcases pair_unique hn rx ry v v (by omega) with ⟨e,_⟩|⟨e,_⟩ <;> simpa [e] using hx

theorem negative {n} (hn : 2≤n) : defect (realizable hn) (entry_reachable hn)<0 := by
  obtain ⟨_,ub,lb,_⟩ := bounds hn
  have gl := (gap_bands hn).2
  have le : 3≤last n := by unfold last; omega
  have m := Nat.mul_le_mul_right (Q n-B n) le
  have base : last n*(Q n-B n)≤L n := by rw [Nat.mul_sub]; omega
  have small : 3*(Q n-B n)≤L n := m.trans base
  have neg : u n<L n := by omega
  rw [(degrees hn).2.2]
  omega

/-- Two positive constant multiples of M log M bound the magnitude of
the actual entry defect for all sufficiently large indices. -/
theorem loss_order : ∃ c C : ℝ,0<c ∧ c≤C ∧
    ∀ᶠ n : Nat in atTop, ∃ hn : 2≤n,
      c*((M n:ℝ)*Real.log (M n)) ≤ -(defect (realizable hn) (entry_reachable hn):ℝ) ∧
      -(defect (realizable hn) (entry_reachable hn):ℝ) ≤ C*((M n:ℝ)*Real.log (M n)) := by
  let k : ℝ := 1/(3*Real.log 3)
  have lg : 0<Real.log 3 := Real.log_pos (by norm_num)
  have pk : 0<k := by dsimp [k]; positivity
  have lim := normalized_loss
  change Tendsto _ atTop (nhds k) at lim
  have lower := lim (Ioi_mem_nhds (show k/2<k by linarith))
  have upper := lim (Iio_mem_nhds (show k<2*k by linarith))
  refine ⟨k/2,2*k,by positivity,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 2,lower,upper] with n hn lo hi
  have capPos : 1<(M n:ℝ) := by
    exact_mod_cast (show 1<M n by have := positive n; unfold M; omega)
  have mp : 0<(M n:ℝ)*Real.log (M n) := mul_pos (by linarith) (Real.log_pos capPos)
  change k/2<((L n:ℝ)-u n)/((M n:ℝ)*Real.log (M n)) at lo
  change ((L n:ℝ)-u n)/((M n:ℝ)*Real.log (M n))<2*k at hi
  have a := (lt_div_iff₀ mp).mp lo
  have b := (div_lt_iff₀ mp).mp hi
  refine ⟨hn,?_⟩
  rw [(degrees hn).2.2]
  push_cast
  constructor <;> linarith
end
end HiddenDegree.InterlacedSums
