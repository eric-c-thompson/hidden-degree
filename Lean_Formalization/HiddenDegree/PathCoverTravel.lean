import HiddenDegree.CompulsoryEntryTravel
import HiddenDegree.GridBands
import HiddenDegree.PositiveDefect

/-! Exact travel on paths whose terminal doubled count forces a visit. -/
namespace HiddenDegree.PathCoverTravel
open Walk EvenShadow PolynomialFibers PolynomialBounds PolynomialConsequences CompulsoryEntryTravel
open private length_append from HiddenDegree.EvenShadow
noncomputable section

def out (v : Nat → Nat) : Nat → List Nat
  | 0 => []
  | i+1 => out v i ++ [v (i+1)]

def back (v : Nat → Nat) : Nat → List Nat
  | 0 => []
  | i+1 => v i :: back v i

def labels (v : Nat → Nat) (m : Nat) := emissions 0 (v 0) (out v m)

theorem last_out (v) (i) : endpoint (v 0) (out v i)=v i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [out,endpoint_append,endpoint]

theorem last_back (v) (i) : endpoint (v i) (back v i)=v 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem adds (v) (i a) : a∈labels v (i+1) ↔
    a∈labels v i ∨ a=v i+v (i+1) ∨ a=2*v (i+1) := by
  change a∈emissions 0 (v 0) (out v i++[v (i+1)]) ↔ _
  rw [mem_emissions_append,last_out]
  have old : 2*v i∈labels v i := by
    induction i with
    | zero => simp [labels,out,emissions]
    | succ i _ =>
      change _∈emissions 0 (v 0) (_++[_])
      rw [mem_emissions_append,last_out]
      exact Or.inr (by simp [emissions])
  simp only [emissions,Nat.zero_add,List.mem_cons,List.not_mem_nil,or_false]
  change (a∈labels v i ∨ a=2*v i ∨ a=v i+v (i+1) ∨ a=2*v (i+1)) ↔ _
  grind

theorem mem_labels (v) (m a) : a∈labels v m ↔
    (∃ i≤m,2*v i=a) ∨ ∃ i<m,v i+v (i+1)=a := by
  induction m with
  | zero => simp [labels,out,emissions,eq_comm]
  | succ m ih =>
    rw [adds,ih]
    constructor
    · rintro ((⟨i,hi,e⟩ | ⟨i,hi,e⟩) | e | e)
      · exact Or.inl ⟨i,by omega,e⟩
      · exact Or.inr ⟨i,by omega,e⟩
      · exact Or.inr ⟨m,by omega,e.symm⟩
      · exact Or.inl ⟨m+1,le_rfl,e.symm⟩
    · rintro (⟨i,hi,e⟩|⟨i,hi,e⟩)
      · rcases Nat.lt_or_eq_of_le hi with h|rfl
        · exact Or.inl (Or.inl ⟨i,by omega,e⟩)
        · exact Or.inr (Or.inr e.symm)
      · by_cases eq : i=m
        · exact Or.inr (Or.inl (eq ▸ e.symm))
        · exact Or.inl (Or.inr ⟨i,by omega,e⟩)

theorem back_emits (v) (m a) : a∈emissions 0 (v m) (back v m) ↔ a∈labels v m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [back,emissions,Nat.zero_add,List.mem_cons,ih,adds]
    rw [Nat.add_comm (v (m+1)) (v m)]
    tauto

theorem travel (v) (m) :
    Walk.length (v 0) (out v m)=GridBands.length v m ∧
    Walk.length (v m) (back v m)=GridBands.length v m := by
  induction m with
  | zero => simp [out,back,Walk.length,GridBands.length]
  | succ m ih =>
    rw [out,back,length_append,last_out]
    simp only [Walk.length,ih.1,ih.2,Nat.add_zero,GridBands.length,Finset.sum_range_succ]
    have symm : distance (v (m+1)) (v m)=distance (v m) (v (m+1)) := Nat.add_comm .. 
    simp [symm,Nat.add_comm]

theorem real {v m} (zero : v 0=0) : OddWalkRealizable (labels v m) := by
  refine ⟨out v m++back v m,?_,?_⟩
  · change endpoint 0 _=0
    simpa only [zero] using
      (show endpoint (v 0) (out v m++back v m)=v 0 by rw [endpoint_append,last_out,last_back])
  · intro a
    have both : a∈emissions 0 (v 0) (out v m++back v m) ↔ a∈labels v m := by
      rw [mem_emissions_append,last_out,back_emits]
      exact ⟨fun h => h.elim id id,Or.inr⟩
    simpa only [zero] using both

/-- A potential on reachable heights is allowed to decrease along an edge.
Both directional changes are bounded by its travel cost. -/
theorem variation {A : List Nat} (p : Nat → Nat)
    (edge : ∀ x y, Reaches A 0 x → Reaches A 0 y → x+y∈A → p x≤p y+distance x y ∧ p y≤p x+distance x y)
    {x} (rx : Reaches A 0 x) {xs} (ok : Valid A x xs) :
    p x≤p (endpoint x xs)+Walk.length x xs ∧
    p (endpoint x xs)≤p x+Walk.length x xs ∧
    ∀ z∈x::xs,2*p z≤p x+p (endpoint x xs)+Walk.length x xs := by
  induction xs generalizing x with
  | nil => simp [endpoint,Walk.length]; omega
  | cons y ys ih =>
    have tail : Valid A y ys := fun a ha => ok a (by simp [emissions,ha])
    have sum : x+y∈A := ok _ (by simp [emissions])
    have ry : Reaches A 0 y := by
      by_cases e : x=y
      · exact e ▸ rx
      · exact .step rx (tail _ (by simpa using vertex_emission 0 y ys)) e sum
    have stepBound := edge x y rx ry sum
    have rest := ih ry tail
    change p x≤p (endpoint y ys)+(distance x y+Walk.length y ys) ∧
      p (endpoint y ys)≤p x+(distance x y+Walk.length y ys) ∧
      ∀ z∈x::y::ys,2*p z≤p x+p (endpoint y ys)+(distance x y+Walk.length y ys)
    refine ⟨by omega,by omega,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    · have := rest.2.2 z hz
      omega

end
end HiddenDegree.PathCoverTravel
