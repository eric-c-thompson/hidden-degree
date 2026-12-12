import HiddenDegree.PoleResidue

namespace HiddenDegree.TwoPoleDegree
open Walk FigureTwo CollapseFamily Residual
noncomputable section

/-- Cross from one pole to the other through successive leaves, in descending order. -/
def zig : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,a,b => (2*n+1)::b::zig n b a

theorem zig_end (n a b : Nat) :
    endpoint a (zig n a b) = if n%2=0 then a else b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [zig,endpoint,endpoint,ih]
    split_ifs <;> omega

theorem zig_edges {q n a b : Nat} (le : n≤q)
    (poles : (a=0 ∧ b=2*q) ∨ (a=2*q ∧ b=0)) :
    Residual.edges a (zig n a b)=spokes q n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have tail := ih (a := b) (b := a) (by omega) (by omega)
    rw [zig,Residual.edges,if_neg (by omega),Residual.edges,if_neg (by omega),tail,spokes]
    rcases poles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · rw [@Sym2.eq_swap _ (2*q) (2*n+1),@Sym2.eq_swap _ (2*n+1) 0,
        Multiset.cons_swap]

set_option maxHeartbeats 400000 in
private theorem zig_profile {q n a b : Nat} (pos : 0<n) (le : n≤q)
    (poles : (a=0 ∧ b=2*q) ∨ (a=2*q ∧ b=0)) (x : Nat) :
    x∈emissions 0 a (zig n a b) ↔
      x=0 ∨ x=4*q ∨ (x%2=1 ∧ x<2*n) ∨ (x%2=1 ∧ 2*q<x ∧ x<2*q+2*n) ∨
      (x%4=2 ∧ x<4*n) := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n
      simp only [zig,emissions,List.mem_cons,List.not_mem_nil,or_false]
      omega
    have tail := ih (a := b) (b := a) (by omega) (by omega) (by omega)
    rw [zig,emissions,emissions]
    have lo : (x%2=1 ∧ x<2*(n+1)) ↔ x=2*n+1 ∨ (x%2=1 ∧ x<2*n) := by omega
    have hi : (x%2=1 ∧ 2*q<x ∧ x<2*q+2*(n+1)) ↔
        x=2*q+(2*n+1) ∨ (x%2=1 ∧ 2*q<x ∧ x<2*q+2*n) := by omega
    have dbl : (x%4=2 ∧ x<4*(n+1)) ↔ x=2*(2*n+1) ∨ (x%4=2 ∧ x<4*n) := by omega
    simp only [List.mem_cons,tail,lo,hi,dbl,Nat.zero_add]
    rcases poles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [Nat.zero_add,Nat.mul_zero,Nat.add_comm (2*n+1) (2*q)]
      simp only [or_assoc,or_left_comm,or_comm,or_self_left,or_self]
    · rw [Nat.add_zero,show 2*(2*q)=4*q by omega]
      simp only [or_assoc,or_left_comm,or_comm,or_self_left,or_self]

theorem zig_support {q : Nat} (pos : 0<q) (x : Nat) :
    x∈emissions 0 0 (zig q 0 (2*q)) ↔ x∈twoPoleLabels q := by
  rw [zig_profile pos le_rfl (Or.inl ⟨rfl,rfl⟩),mem_twoPoleLabels]
  omega

theorem euler_even {q : Nat} (pos : 0<q) (even : q%2=0) :
    ∃ xs, OddAdmissible xs ∧ (∀ x,x∈emissions 0 0 xs ↔ x∈twoPoleLabels q) ∧
      Residual.edges 0 xs=spokes q q ∧ length 0 xs=q*(2*q) := by
  have eq := zig_edges (q := q) (n := q) (a := 0) (b := 2*q) le_rfl (Or.inl ⟨rfl,rfl⟩)
  refine ⟨zig q 0 (2*q),?_,zig_support pos,eq,?_⟩
  · rw [OddAdmissible,zig_end,if_pos even]
  · rw [←edges_cost,eq,spokes_cost le_rfl]

private theorem concat (a : Nat) (xs ys : List Nat) :
    Residual.edges a (xs++ys)=Residual.edges a xs+Residual.edges (endpoint a xs) ys := by
  induction xs generalizing a with
  | nil => simp [Residual.edges,endpoint]
  | cons b xs ih =>
    simp only [List.cons_append,Residual.edges,endpoint,ih]
    split <;> simp

theorem double_spoke {q h : Nat} (odd : q%2=1) (leaf : h%2=1) (lt : h<2*q) :
    ∃ xs, OddAdmissible xs ∧ (∀ x,x∈emissions 0 0 xs ↔ x∈twoPoleLabels q) ∧
      Residual.edges 0 xs=spokes q q+(s(2*q,h) ::ₘ s(h,0) ::ₘ 0) ∧
      length 0 xs=q*(2*q)+2*q := by
  have pos : 0<q := by omega
  have ep : endpoint 0 (zig q 0 (2*q))=2*q := by rw [zig_end,if_neg (by omega)]
  have eq := zig_edges (q := q) (n := q) (a := 0) (b := 2*q) le_rfl (Or.inl ⟨rfl,rfl⟩)
  have E : Residual.edges 0 (zig q 0 (2*q)++[h,0])=
      spokes q q+(s(2*q,h) ::ₘ s(h,0) ::ₘ 0) := by
    rw [concat,ep,eq,Residual.edges,if_neg (by omega),Residual.edges,if_neg (by omega),Residual.edges]
  refine ⟨zig q 0 (2*q)++[h,0],?_,?_,E,?_⟩
  · rw [OddAdmissible,endpoint_append,ep]; rfl
  · intro x
    rw [mem_emissions_append,zig_support pos,ep,mem_twoPoleLabels]
    simp only [emissions,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · rw [←edges_cost,E,add_cost,spokes_cost le_rfl,cons_cost,cons_cost]
    have : cost 0=0 := by simp [cost]
    unfold distance; omega

end
end HiddenDegree.TwoPoleDegree
