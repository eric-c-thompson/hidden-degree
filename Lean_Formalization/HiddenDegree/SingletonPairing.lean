import HiddenDegree.Pairing
import Batteries.Tactic.OpenPrivate

namespace HiddenDegree.Pairing
open private sum_counts from HiddenDegree.Pairing

/-- A distinguished positive singleton strictly increases the sum of
group maxima when the required list has even length. Other groups may
repeat any height, including the distinguished height. -/
theorem singleton_penalty {L : List Nat} (sorted : L.Pairwise (·>·))
    (positive : ∀ a∈L,0<a) (even : L.length%2=0)
    (z : Nat) (hz : 0<z) (G : List Group) (cover : ∀ a∈L,a=z ∨ a∈members G) :
    (alternate L).sum+1≤z+(charges G).sum := by
  let H : List Group := (z,z)::G
  have all (a) (ha : a∈L) : a∈members H := by
    change a∈z::z::members G
    rcases cover a ha with rfl|yes <;> simp [*]
  have nd : L.Nodup := sorted.imp (fun {_ _} h => ne_of_gt h)
  have demand (t) : count t (alternate L)=(count t L+1)/2 := by
    rw [←sorted_charges sorted,threshold_attained sorted]
  have cmp (t) : count t (alternate L)≤count t (charges H) :=
    (demand t).trans_le (threshold_lower nd all t)
  have strict : count 0 (alternate L)<count 0 (charges H) := by
    have tail : count 0 (L.erase z)≤2*count 0 (charges G) := by
      have smaller := threshold_lower (nd.erase z) (G := G) (by
        intro a ha
        have diff : a≠z := by rintro rfl; exact (List.Nodup.not_mem_erase nd) ha
        exact (cover a (List.mem_of_mem_erase ha)).resolve_left diff) 0
      omega
    have active (S : List Nat) (p : ∀ a∈S,0<a) : count 0 S=S.length := by
      unfold count
      rw [List.filter_eq_self.mpr (by intro a ha; exact decide_eq_true (p a ha))]
    have sz : L.length≤(L.erase z).length+1 := by
      by_cases h : z∈L
      · rw [List.length_erase_of_mem h]; omega
      · rw [List.erase_of_not_mem h]; omega
    have charge0 : count 0 (charges H)=count 0 (charges G)+1 := by
      change count 0 (max z z::charges G)=_
      simp [count,hz]
    rw [active _ (fun a ha => positive a (List.mem_of_mem_erase ha))] at tail
    rw [demand,active L positive,charge0]
    omega
  let B := (alternate L ++ charges H).toFinset.sup id+1
  have ba (x) (hx : x∈alternate L) : x≤B :=
    (Finset.le_sup (s := (alternate L++charges H).toFinset) (f := id)
      (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl hx)))).trans (Nat.le_succ _)
  have bg (x) (hx : x∈charges H) : x≤B :=
    (Finset.le_sup (s := (alternate L++charges H).toFinset) (f := id)
      (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inr hx)))).trans (Nat.le_succ _)
  have sum : (alternate L).sum<(charges H).sum := by
    rw [←sum_counts _ B ba,←sum_counts _ B bg]
    exact Finset.sum_lt_sum (fun i _ => cmp i) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),strict⟩
  simpa only [H,charges,List.map_cons,List.sum_cons,max_self] using Nat.succ_le_of_lt sum

end HiddenDegree.Pairing
