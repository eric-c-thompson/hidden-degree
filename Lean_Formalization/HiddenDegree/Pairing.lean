import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Appendix A. A singleton can be recorded as a pair with equal endpoints.
A competing list may repeat endpoints, use additional heights and revisit
groups. Only coverage of the required heights enters the lower bound. -/
namespace HiddenDegree.Pairing

abbrev Group := Nat × Nat
def members (G : List Group) := G.flatMap (fun p => [p.1,p.2])
def charges (G : List Group) := G.map (fun p => max p.1 p.2)
def count (t : Nat) (L : List Nat) := (L.filter (fun x => decide (t<x))).length

def greedy : List Nat → List Group
  | [] => []
  | [x] => [(x,x)]
  | x::y::xs => (x,y)::greedy xs

def alternate : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x::_::xs => x::alternate xs

theorem covers (L : List Nat) (x : Nat) : x∈members (greedy L) ↔ x∈L := by
  induction L using greedy.induct with
  | case1 => simp [greedy,members]
  | case2 a => simp [greedy,members]
  | case3 a b xs ih =>
    change x∈a::b::members (greedy xs) ↔ _
    simp only [List.mem_cons,ih]

theorem sorted_charges {L : List Nat} (sorted : L.Pairwise (·>·)) :
    charges (greedy L)=alternate L := by
  induction L using greedy.induct with
  | case1 => rfl
  | case2 a => simp [charges,greedy,alternate]
  | case3 a b xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    have ab : b<a := first b (by simp)
    change max a b::charges (greedy xs)=a::alternate xs
    rw [max_eq_left ab.le,ih (List.pairwise_cons.mp tail).2]

private theorem count_cons (t x : Nat) (xs : List Nat) :
    count t (x::xs)=(if t<x then 1 else 0)+count t xs := by
  by_cases h : t<x <;> simp [count,h,Nat.add_comm]

private theorem group_capacity (t : Nat) (G : List Group) :
    count t (members G) ≤ 2*count t (charges G) := by
  induction G with
  | nil => simp [members,count]
  | cons p ps ih =>
    change count t (p.1::p.2::members ps) ≤ 2*count t (max p.1 p.2::charges ps)
    simp only [count_cons]
    split_ifs <;> omega

theorem threshold_lower {L : List Nat} {G : List Group}
    (nd : L.Nodup) (cover : ∀ x∈L,x∈members G) (t : Nat) :
    (count t L+1)/2 ≤ count t (charges G) := by
  let keep := fun x : Nat => decide (t<x)
  have incl : (L.filter keep).toFinset ⊆ ((members G).filter keep).toFinset := by
    intro x hx
    obtain ⟨mem,active⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨cover x mem,active⟩)
  have c := (Finset.card_le_card incl).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup (nd.filter _)] at c
  change count t L≤count t (members G) at c
  have bound := group_capacity t G
  omega

theorem threshold_attained {L : List Nat} (sorted : L.Pairwise (·>·)) (t : Nat) :
    count t (charges (greedy L))=(count t L+1)/2 := by
  rw [sorted_charges sorted]
  induction L using greedy.induct with
  | case1 => simp [alternate,count]
  | case2 a =>
    simp only [alternate,count_cons,show count t []=0 by simp [count]]
    split <;> decide
  | case3 a b xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨second,order⟩ := List.pairwise_cons.mp tail
    have ab : b<a := first b (by simp)
    rw [alternate,count_cons,count_cons,count_cons,ih order]
    by_cases h : t<b
    · rw [if_pos h,if_pos (h.trans ab)]; omega
    · have none : count t xs=0 := by
        unfold count
        rw [List.filter_eq_nil_iff.mpr (by
          intro x hx
          have bx : x<b := second x hx
          simp [show ¬t<x by omega])]
        rfl
      rw [if_neg h,none]
      split <;> decide

private theorem sum_counts (L : List Nat) (B : Nat) (cap : ∀ x∈L,x≤B) :
    (∑ t∈Finset.range B,count t L)=L.sum := by
  induction L with
  | nil => simp [count]
  | cons x xs ih =>
    have sub : x≤B := cap x (by simp)
    have cut : (Finset.range B).filter (fun t => t<x)=Finset.range x := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    simp only [count_cons,Finset.sum_add_distrib,Finset.sum_boole,cut,Finset.card_range,
      Nat.cast_id,List.sum_cons,ih (fun y hy => cap y (by simp [hy]))]

theorem optimal {L : List Nat} (sorted : L.Pairwise (·>·)) (G : List Group)
    (cover : ∀ x∈L,x∈members G) : (alternate L).sum≤(charges G).sum := by
  let B := (alternate L ++ charges G).toFinset.sup id
  have ba (x) (hx : x∈alternate L) : x≤B :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl hx)))
  have bg (x) (hx : x∈charges G) : x≤B :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inr hx)))
  have nd : L.Nodup := sorted.imp (fun {_ _} h => ne_of_gt h)
  rw [←sum_counts _ B ba,←sum_counts _ B bg,←sorted_charges sorted]
  exact Finset.sum_le_sum (fun t _ => (threshold_attained sorted t).trans_le (threshold_lower nd cover t))

end HiddenDegree.Pairing
