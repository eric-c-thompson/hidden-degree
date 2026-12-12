import HiddenDegree.InterlacedVertices
import HiddenDegree.PathCoverDegrees
namespace HiddenDegree.InterlacedSums
open Walk PathCoverTravel EvenShadow LadderEntry CompulsoryEntryTravel
noncomputable section

def z (n k : Nat) := if k%2=0 then low (k/2) else high n (k/2)
def last (n : Nat) := 2*n-1
def A (n : Nat) := PathCoverTravel.labels (z n) (last n)
def u (n : Nat) := high n (n-1)

theorem origin (n) : z n 0=0 := by simp [z,low]
theorem terminal_eq {n} (hn : 2≤n) : z n (last n)=u n := by
  have eq : last n=2*(n-1)+1 := by unfold last; omega
  simp [z,u,eq,show (2*(n-1)+1)/2=n-1 by omega]
theorem vertex_index {n k} (hn : 2≤n) (hk : k≤last n) : Vertex n (z n k) := by
  have lt : k/2<n := by unfold last at hk; omega
  unfold z
  split
  · exact Or.inl ⟨_,lt,rfl⟩
  · exact Or.inr ⟨_,lt,rfl⟩

theorem indexed {n x} (hn : 2≤n) (hx : Vertex n x) : ∃ i≤last n,x=z n i := by
  rcases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact ⟨2*i,by unfold last; omega,by simp [z]⟩
  · exact ⟨2*i+1,by unfold last; omega,by simp [z,show (2*i+1)/2=i by omega]⟩

theorem inject {n i j} (hn : 2≤n) (hi : i≤last n) (hj : j≤last n) (eq : z n i=z n j) : i=j := by
  have li : i/2<n := by unfold last at hi; omega
  have lj : j/2<n := by unfold last at hj; omega
  have up := (gap_bands hn).1
  have kp : 0<K n := Nat.pow_pos (by decide) ..
  have h1 := low_bound li
  have h2 := low_bound lj
  have h3 := high_bound li
  have h4 := high_bound lj
  have mono : StrictMono low := fun a b h => by have := low_gap h; omega
  unfold z at eq
  split_ifs at eq with a b b
  · have := mono.injective eq; omega
  · omega
  · omega
  · have p := Nat.eq_of_mul_eq_mul_left kp (Nat.add_left_cancel eq)
    have := (Nat.pow_right_injective (by decide : 1<3)) p
    omega

theorem high_even (n i : Nat) : high n i%2=0 := by
  have q : Odd (Q n) := (show Odd (3:Nat) by decide).pow
  have k : Odd (K n) := (show Odd (3:Nat) by decide).pow
  have power : Odd ((3:Nat)^i) := (show Odd (3:Nat) by decide).pow
  have p := k.mul power
  obtain ⟨x,ex⟩ := q; obtain ⟨y,ey⟩ := p
  unfold high; omega

private theorem adjacent_parity {n i} (h : i≠0) :
    (z n i+z n (i+1))%2=1 := by
  have lowOdd {j} (hj : j≠0) : low j%2=1 := by
    obtain ⟨t,e⟩ := (show Odd ((3:Nat)^j) from (show Odd (3:Nat) by decide).pow)
    simp only [low,if_neg hj]; omega
  by_cases ev : i%2=0
  · have lo := lowOdd (j := i/2) (by omega)
    have hi := high_even n ((i+1)/2)
    simp only [z,if_pos ev,if_neg (by omega : (i+1)%2≠0)]
    omega
  · have lo := lowOdd (j := (i+1)/2) (by omega)
    have hi := high_even n (i/2)
    simp only [z,if_neg ev,if_pos (by omega : (i+1)%2=0)]
    omega

theorem formal {n x} (hn : 2≤n) : 2*x∈A n ↔ Vertex n x ∨ x=extra n := by
  rw [A,PathCoverTravel.mem_labels]
  constructor
  · rintro (⟨i,hi,e⟩|⟨i,hi,e⟩)
    · have eq : x=z n i := by omega
      exact eq ▸ Or.inl (vertex_index hn hi)
    · by_cases iz : i=0
      · subst i
        have half := (extra_facts n).1
        simp [z,low,high] at e
        exact Or.inr (by omega)
      · have := adjacent_parity (n := n) iz; omega
  · rintro (hx|rfl)
    · obtain ⟨i,hi,rfl⟩ := indexed hn hx
      exact Or.inl ⟨i,hi,rfl⟩
    · exact Or.inr ⟨0,by unfold last; omega,by simpa [z,low,high] using (extra_facts n).1.symm⟩

theorem represents {n a} (hn : 2≤n) (ha : a∈A n) : ∃ x y,Vertex n x ∧ Vertex n y ∧ x+y=a := by
  rcases (PathCoverTravel.mem_labels ..).mp ha with ⟨i,hi,e⟩|⟨i,hi,e⟩
  · exact ⟨_,_,vertex_index hn hi,vertex_index hn hi,by omega⟩
  · exact ⟨_,_,vertex_index hn hi.le,vertex_index hn hi,e⟩

private theorem reach_index {n i} (hn : 2≤n) (hi : i≤last n) : Reaches (A n) 0 (z n i) := by
  induction i with
  | zero =>
    rw [origin]
    exact .refl ((formal hn).mpr (Or.inl (Or.inl ⟨0,by omega,by simp [low]⟩)))
  | succ i ih =>
    have ih' := ih (by omega)
    have different : z n i≠z n (i+1) := fun e => (Nat.ne_of_lt (Nat.lt_succ_self _)) (inject hn (by omega) hi e)
    exact .step ih' ((formal hn).mpr (Or.inl (vertex_index hn hi))) different
      ((PathCoverTravel.mem_labels ..).mpr (Or.inr ⟨i,hi,rfl⟩))

theorem component {n x} (hn : 2≤n) : Reaches (A n) 0 x ↔ Vertex n x := by
  constructor
  · intro r
    induction r with
    | refl _ => exact Or.inl ⟨0,by omega,by simp [low]⟩
    | @step x y path fy ne edge ih =>
      rcases (formal hn).mp fy with member|rfl
      · exact member
      · obtain ⟨a,b,ha,hb,sum⟩ := represents hn edge
        exact (extra_excluded hn ih ha hb ((Nat.add_comm ..).trans sum.symm)).elim
  · intro h; obtain ⟨i,hi,rfl⟩ := indexed hn h; exact reach_index hn hi

theorem path {n} (hn : 2≤n) : OrderedPath (z n) (last n) := by
  refine ⟨origin _,fun _ hi _ hj eq => inject hn hi hj eq,?_,?_,?_⟩
  · intro x
    exact (component hn).trans ⟨indexed hn,fun ⟨i,hi,eq⟩ => eq ▸ vertex_index hn hi⟩
  · intro i hi j hj mem
    have vi := vertex_index hn hi
    have vj := vertex_index hn hj
    rcases (PathCoverTravel.mem_labels ..).mp mem with ⟨k,hk,e⟩|⟨k,hk,e⟩
    · have vk := vertex_index hn hk
      rcases pair_unique hn vi vj vk vk (by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
        exact Or.inl (inject hn hi hj (a.trans b.symm))
    · rcases pair_unique hn vi vj (vertex_index hn hk.le) (vertex_index hn hk) e.symm with ⟨a,b⟩|⟨a,b⟩
      · have := inject hn hi hk.le a; have := inject hn hj hk b; omega
      · have := inject hn hi hk a; have := inject hn hj hk.le b; omega
  · intro i hi j hj e
    have vk := vertex_index (n := n) hn (le_refl (last n))
    rcases pair_unique hn (vertex_index hn hi) (vertex_index hn hj) vk vk (by omega) with ⟨a,_⟩|⟨a,_⟩ <;>
      exact inject hn hi le_rfl a
end
end HiddenDegree.InterlacedSums
