import HiddenDegree.PoleCrossings
import HiddenDegree.EulerMultiset
import Mathlib.Combinatorics.SimpleGraph.Paths
import Batteries.Tactic.OpenPrivate

/-! Undirected edge multisets for unrestricted height walks. Stationary steps
have no edge, no cost and no effect on the boundary. -/
namespace HiddenDegree.Residual
open Walk EulerMultiset
open private toggle join_endpoints from HiddenDegree.EulerMultiset
noncomputable section

def edges : Nat → List Nat → Multiset (Sym2 Nat)
  | _, [] => 0
  | a, b::xs => if a=b then edges b xs else s(a,b) ::ₘ edges b xs

def weight : Sym2 Nat → Nat := Sym2.lift ⟨distance,fun _ _ => Nat.add_comm ..⟩
def cost (E : Multiset (Sym2 Nat)) := (E.map weight).sum

theorem cons_cost (a b : Nat) (E : Multiset (Sym2 Nat)) :
    cost (s(a,b) ::ₘ E)=distance a b+cost E := by
  simp only [cost,Multiset.map_cons,Multiset.sum_cons]
  rfl

theorem add_cost (E F : Multiset (Sym2 Nat)) : cost (E+F)=cost E+cost F := by
  simp [cost]

theorem edges_cost (a : Nat) (xs : List Nat) : cost (edges a xs)=length a xs := by
  induction xs generalizing a with
  | nil => simp [edges,cost,length]
  | cons b xs ih =>
    by_cases h : a=b
    · subst a; simp [edges,ih,length,distance]
    · rw [edges,if_neg h,cons_cost,ih,length]

theorem edges_boundary (a : Nat) (xs : List Nat) :
    boundary (edges a xs) a (endpoint a xs) := by
  induction xs generalizing a with
  | nil =>
    intro z
    by_cases h : z=a <;> simp [edges,incidence,endpoint,h]
  | cons b xs ih =>
    by_cases h : a=b
    · subst a; rw [edges,if_pos rfl,endpoint]; exact ih b
    · rw [edges,if_neg h,endpoint]; exact (toggle h).mpr (ih b)

theorem no_loop (a : Nat) (xs : List Nat) {e} (h : e∈edges a xs) : ¬e.IsDiag := by
  induction xs generalizing a with
  | nil => simp [edges] at h
  | cons b xs ih =>
    rw [edges] at h
    split at h
    · exact ih _ h
    · rcases Multiset.mem_cons.mp h with rfl|tail
      · rwa [Sym2.mk_isDiag_iff]
      · exact ih _ tail

theorem edge_of_step {a x y : Nat} {xs : List Nat} (ne : x≠y)
    (hit : (x,y)∈Walk.steps a xs ∨ (y,x)∈Walk.steps a xs) : s(x,y)∈edges a xs := by
  induction xs generalizing a with
  | nil => simp [Walk.steps] at hit
  | cons b xs ih =>
    simp only [Walk.steps,List.mem_cons,Prod.mk.injEq] at hit
    rcases hit with (⟨rfl,rfl⟩|t)|(⟨rfl,rfl⟩|t)
    · rw [edges,if_neg ne]; exact Multiset.mem_cons_self .. 
    · have := ih (a := b) (Or.inl t)
      rw [edges]; split <;> simp [this]
    · rw [edges,if_neg (Ne.symm ne),Sym2.eq_swap]; exact Multiset.mem_cons_self ..
    · have := ih (a := b) (Or.inr t)
      rw [edges]; split <;> simp [this]

abbrev complete : SimpleGraph Nat := ⊤

theorem path_cost {a b : Nat} (p : complete.Walk a b) :
    distance a b≤cost (p.edges : Multiset (Sym2 Nat)) := by
  induction p with
  | nil => simp [distance]
  | @cons a b c adj p ih =>
    change distance a c≤cost (s(a,b) ::ₘ (p.edges : Multiset (Sym2 Nat)))
    rw [cons_cost]; unfold distance at *; omega

theorem path_in_residue {E : Multiset (Sym2 Nat)} {a b : Nat}
    (free : ∀ e∈E, ¬e.IsDiag) (bal : boundary E a b) :
    ∃ p : complete.Walk a b, p.IsPath ∧ (p.edges : Multiset (Sym2 Nat))≤E ∧
      distance a b≤cost (p.edges : Multiset (Sym2 Nat)) ∧
      cost (p.edges : Multiset (Sym2 Nat))≤cost E := by
  have allowed (e) (he : e∈E) : e∈complete.edgeSet := by
    induction e using Sym2.ind with
    | _ x y =>
      change x≠y
      exact fun h => free _ he (Sym2.mk_isDiag_iff.mpr h)
  obtain ⟨p,hp⟩ := join_endpoints E allowed a b bal
  have sub : (p.bypass.edges : Multiset (Sym2 Nat)) ≤ E :=
    le_trans ((Multiset.le_iff_subset (Multiset.coe_nodup.mpr p.bypass_isPath.isTrail.edges_nodup)).mpr
      (Multiset.coe_subset.mpr p.edges_bypass_subset)) hp
  refine ⟨p.bypass,p.bypass_isPath,sub,path_cost _,?_⟩
  obtain ⟨F,rfl⟩ := exists_add_of_le sub
  rw [add_cost]
  omega

end
end HiddenDegree.Residual
