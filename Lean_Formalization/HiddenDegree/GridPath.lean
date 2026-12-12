import HiddenDegree.GridEncoding
import Mathlib.Data.Fintype.Pi

/-! A reflected Hamiltonian path through the d-dimensional grid, with a finite inverse. -/
namespace HiddenDegree.GridPath
open GridEncoding

private def reflect (K q s : Nat) := if q%2=0 then s else K-1-s

private theorem reflect_lt {K q s : Nat} (hs : s<K) : reflect K q s<K := by unfold reflect; split <;> omega

private theorem reflect_twice {K q s : Nat} (hs : s<K) : reflect K q (reflect K q s)=s := by
  unfold reflect; split <;> omega

def snake {m : Nat} (hp : 0<m) : (d : Nat) → Nat → Point d m
  | 0,_ => Fin.elim0
  | d+1,i =>
    let K := m^d
    let q := i/K
    Fin.cons ⟨q%m,Nat.mod_lt _ hp⟩ (snake hp d (reflect K q (i%K)))

private theorem layer {m q s : Nat} (hp : 0<m) (d : Nat) (hq : q<m) (hs : s<m^d) :
    snake hp (d+1) (q*m^d+s) = Fin.cons ⟨q,hq⟩ (snake hp d (reflect (m^d) q s)) := by
  have div : (q*m^d+s)/m^d=q := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (pow_pos hp d),Nat.div_eq_of_lt hs,Nat.zero_add]
  simp only [snake,div,Nat.mod_eq_of_lt hq,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hs]

theorem origin {m : Nat} (hp : 0<m) (d : Nat) (j : Fin d) : (snake hp d 0 j).val=0 := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    have e := layer hp d (q := 0) (s := 0) hp (pow_pos hp d)
    simp only [Nat.zero_mul,Nat.zero_add,reflect,Nat.zero_mod,if_true] at e
    rw [e]
    exact Fin.cases rfl ih j

theorem covers {m : Nat} (hp : 0<m) (d : Nat) (x : Point d m) :
    ∃ i<m^d, snake hp d i=x := by
  induction d with
  | zero => exact ⟨0,by simp,Subsingleton.elim _ _⟩
  | succ d ih =>
    obtain ⟨j,hj,tail⟩ := ih (fun k => x k.succ)
    let q := (x 0).val
    let s := reflect (m^d) q j
    have hq : q<m := (x 0).isLt
    have hs : s<m^d := reflect_lt hj
    refine ⟨q*m^d+s,?_,?_⟩
    · rw [pow_succ,Nat.mul_comm (m^d) m]
      have b := Nat.mul_le_mul_right (m^d) (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at b
      omega
    · rw [layer hp d hq hs,show reflect (m^d) q s=j from reflect_twice hj,tail]
      funext k
      exact Fin.cases rfl (fun _ => rfl) k

theorem bijection {m : Nat} (hp : 0<m) (d : Nat) :
    Function.Bijective (fun i : Fin (m^d) => snake hp d i.val) := by
  have onto : Function.Surjective (fun i : Fin (m^d) => snake hp d i.val) := by
    intro x
    obtain ⟨i,hi,e⟩ := covers hp d x
    exact ⟨⟨i,hi⟩,e⟩
  exact ⟨(Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,by simp [Point]⟩ |>.injective,onto⟩

private theorem neighbor_symm {d m : Nat} {x y : Point d m} (a : Neighbors x y) : Neighbors y x := by
  obtain ⟨j,diff,off⟩ := a
  exact ⟨j,diff.symm,fun k ne => (off _ ne).symm⟩

private theorem within {d m : Nat} {x y : Point d m} (q : Fin m) (a : Neighbors x y) :
    Neighbors (Fin.cons q x) (Fin.cons q y) := by
  obtain ⟨j,diff,off⟩ := a
  refine ⟨j.succ,by simpa using diff,?_⟩
  intro k
  exact Fin.cases (fun _ => rfl) (fun t ne => by simp [off t (fun eq => ne (congrArg Fin.succ eq))]) k

theorem unit_steps {m : Nat} (hp : 0<m) (d i : Nat) (hi : i+1<m^d) :
    Neighbors (snake hp d i) (snake hp d (i+1)) := by
  induction d generalizing i with
  | zero => simp at hi
  | succ d ih =>
    let K := m^d
    let q := i/K
    let s := i%K
    have kp : 0<K := pow_pos hp d
    have rem : s<K := Nat.mod_lt i kp
    have eq : q*K+s=i := (Nat.mul_comm q K) ▸ Nat.div_add_mod i K
    have total : i+1<m*K := by simpa [pow_succ,mul_comm,K] using hi
    have qlt : q<m := by
      by_contra! le
      have := Nat.mul_le_mul_right K le
      omega
    by_cases inside : s+1<K
    · have next : i+1=q*K+(s+1) := by omega
      rw [next,← eq,layer hp d qlt rem,layer hp d qlt inside]
      apply within
      unfold reflect
      split
      · exact ih _ inside
      · have e : K-1-s=(K-1-(s+1))+1 := by omega
        rw [e]
        exact neighbor_symm (ih _ (by change K-1-(s+1)+1<K; omega))
    · have next : i+1=(q+1)*K+0 := by rw [Nat.add_mul]; omega
      have nl : q+1<m := by
        by_contra! le
        have := Nat.mul_le_mul_right K le
        omega
      rw [next,← eq,layer hp d qlt rem,layer hp d nl kp]
      have same : reflect K q s=reflect K (q+1) 0 := by unfold reflect; split_ifs <;> omega
      rw [same]
      refine ⟨0,Or.inl rfl,?_⟩
      intro k
      exact Fin.cases (fun bad => False.elim (bad rfl)) (fun _ _ => rfl) k

end HiddenDegree.GridPath
