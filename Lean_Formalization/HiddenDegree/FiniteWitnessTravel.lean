import HiddenDegree.FiniteWitnessGraphs
import Mathlib.Tactic.NormNum

namespace HiddenDegree.ExtremalWitnesses.Travel
open Walk

structure Cut where
  shore : List Nat
  weight : Nat
  witness : Nat

def delta (c : Cut) (x y : Nat) := if c.shore.contains x=c.shore.contains y then 0 else 1

def crossings (c : Cut) (h : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => delta c h k + crossings c k ks

private theorem triangle (c : Cut) (a b z : Nat) : delta c a z≤delta c a b+delta c b z := by
  unfold delta; split_ifs <;> simp_all

private theorem straight (c : Cut) (h : Nat) (ks : List Nat) :
    delta c h (endpoint h ks)≤crossings c h ks := by
  induction ks generalizing h with
  | nil => simp [endpoint,crossings,delta]
  | cons k ks ih =>
    exact (triangle c h k (endpoint k ks)).trans (Nat.add_le_add_left (ih k) _)

theorem via (c : Cut) (h : Nat) (ks : List Nat) (z : Nat) (hit : z∈h::ks) :
    delta c h z+delta c z (endpoint h ks)≤crossings c h ks := by
  induction ks generalizing h with
  | nil => obtain rfl := List.mem_singleton.mp hit; simp [delta,crossings,endpoint]
  | cons k ks ih =>
    rcases List.mem_cons.mp hit with rfl | tail
    · simpa [delta] using straight c z (k::ks)
    · have tr := triangle c h k z
      have path := ih k tail
      change _+delta c z (endpoint k ks)≤delta c h k+crossings c k ks
      omega

def total (cuts : List Cut) (f : Cut → Nat) := (cuts.map fun c => c.weight*f c).sum

private theorem total_add (cuts : List Cut) (f g : Cut → Nat) :
    total cuts (fun c => f c+g c)=total cuts f+total cuts g := by
  induction cuts with
  | nil => simp [total]
  | cons c cs ih => simp [total,Nat.mul_add] at *; omega

private theorem total_le (cuts : List Cut) (f g : Cut → Nat) (le : ∀ c∈cuts,f c≤g c) :
    total cuts f≤total cuts g := by
  induction cuts with
  | nil => exact le_rfl
  | cons c cuts ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (le c (by simp)))
      (ih (fun x hx => le x (List.mem_cons_of_mem _ hx)))

def geometry (cuts : List Cut) (ε : Nat) (v counts : List Nat) :=
  v.all fun x => v.all fun y => decide (ε+x+y∈counts → total cuts (fun c => delta c x y)=distance x y)

private theorem length_exact {cuts : List Cut} {ε : Nat} {v counts : List Nat}
    (geo : geometry cuts ε v counts=true) (h : Nat) (ks : List Nat)
    (vs : ∀ x∈h::ks,x∈v) (legal : ∀ z∈emissions ε h ks,z∈counts) :
    total cuts (fun c => crossings c h ks)=length h ks := by
  induction ks generalizing h with
  | nil =>
    have empty (l : List Cut) : (l.map (fun _ => (0:Nat))).sum=0 := by
      induction l <;> simp_all
    simpa [crossings,length,total] using empty cuts
  | cons k ks ih =>
    have tested := List.all_eq_true.mp (List.all_eq_true.mp geo h (vs h (by simp))) k (vs k (by simp))
    have edge := of_decide_eq_true tested (legal _ (by simp [emissions]))
    have rest := ih k (fun x hx => vs x (List.mem_cons_of_mem _ hx)) (fun z hz => legal z (by simp [emissions,hz]))
    change total cuts (fun c => delta c h k+crossings c k ks)=_
    rw [total_add,edge,rest]; rfl

theorem open_lower {cuts : List Cut} {ε : Nat} {v counts : List Nat}
    (geo : geometry cuts ε v counts=true) (h t : Nat) (ks : List Nat)
    (endAt : endpoint h ks=t) (vs : ∀ x∈h::ks,x∈v) (legal : ∀ z∈emissions ε h ks,z∈counts)
    (visited : ∀ c∈cuts,c.witness∈h::ks) :
    total cuts (fun c => delta c h c.witness+delta c c.witness t)≤length h ks := by
  rw [←length_exact geo h ks vs legal,←endAt]
  exact total_le _ _ _ (fun c hc => via c h ks c.witness (visited c hc))

def evenCuts : List Cut :=
  [⟨[7],6,7⟩,⟨[12,2],11,2⟩,⟨[13,4,9],12,9⟩,⟨[2],10,2⟩,⟨[9],5,9⟩,⟨[4,9],9,9⟩]
def oddCuts : List Cut :=
  [⟨[8,1,3,4,12],8,3⟩,⟨[9],9,9⟩,⟨[11],11,11⟩,⟨[4,12],3,12⟩,
   ⟨[1,4,12],7,12⟩,⟨[3],5,3⟩,⟨[12],8,12⟩]

theorem even_positive_length (ks : List Nat) (dest : endpoint 7 ks=1)
    (vertices : ∀ x∈7::ks,x∈evenVertices) (legal : ∀ z∈emissions 0 7 ks,z∈evenCounts)
    (two : 2∈ks) (nine : 9∈ks) : 100≤length 7 ks := by
  have visit (c : Cut) (hc : c∈evenCuts) : c.witness∈7::ks := by
    simp only [evenCuts,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [two,nine]
  exact open_lower (cuts := evenCuts) (by decide) 7 1 ks dest vertices legal visit

theorem odd_closed_length (ks : List Nat) (dest : endpoint 0 ks=0)
    (vertices : ∀ x∈0::ks,x∈oddVertices) (legal : ∀ z∈emissions 1 0 ks,z∈oddCounts)
    (three : 3∈ks) (nine : 9∈ks) (eleven : 11∈ks) (twelve : 12∈ks) : 102≤length 0 ks := by
  have visit (c : Cut) (hc : c∈oddCuts) : c.witness∈0::ks := by
    simp only [oddCuts,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [three,nine,eleven,twelve]
  exact open_lower (cuts := oddCuts) (by decide) 0 0 ks dest vertices legal visit

end HiddenDegree.ExtremalWitnesses.Travel
