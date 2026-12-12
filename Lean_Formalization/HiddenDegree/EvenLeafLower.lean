import HiddenDegree.LeafExcursions
import HiddenDegree.SingletonPairing
import HiddenDegree.EvenShadow
import Batteries.Tactic.OpenPrivate

namespace HiddenDegree.LeafColumns
open Pairing Walk
open private enter enter_emits enter_cost from_even from HiddenDegree.EvenShadow
noncomputable section

def E (k : Nat) := insert 0 ((labelsAt k).map (2+·)).toFinset

theorem mem_E (k n : Nat) : n∈E k ↔
    n=0 ∨ n=2 ∨ ∃ j,1≤j ∧ j≤k ∧ (n=2*j+1 ∨ n=4*j) := by
  simp only [E,Finset.mem_insert,List.mem_toFinset,List.mem_map,label_iff]
  constructor
  · rintro (rfl|⟨a,h,rfl⟩)
    · exact Or.inl rfl
    rcases h with e|odd|dbl
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr ⟨a/2+1,by omega,by omega,by omega⟩)
    · exact Or.inr (Or.inr ⟨a/4+1,by omega,by omega,by omega⟩)
  · rintro (rfl|rfl|⟨j,p,b,h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨0,Or.inl rfl,rfl⟩
    · exact Or.inr ⟨n-2,by omega,by omega⟩

theorem shifted_E (k a : Nat) : 2+a∈E k ↔ a∈labelsAt k := by
  simp [E]

theorem even_columns {k : Nat} (div : k%4=0) :
    (column 1 k).length%2=0 ∧ (column 3 k).length%2=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k=0
    · subst k; decide
    obtain ⟨n,rfl⟩ : ∃ n,k=n+4 := ⟨k-4,by omega⟩
    have prev := ih n (by omega) (by omega)
    rcases four_columns n with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b] <;> simp only [List.length_cons] <;> omega

private theorem singled (p k z : Nat) (hz : 0<z) (G : List Pairing.Group)
    (cover : ∀ a∈column p k,a=z ∨ a∈members G) (hp : p=1 ∨ p=3) :
    (alternate (column p k)).sum+(if k%4=0 then 1 else 0)≤z+(charges G).sum := by
  by_cases div : k%4=0
  · rw [if_pos div]
    exact singleton_penalty (sorted_column ..) (by
      intro a ha
      have := (leaf_iff ..).mp ((in_column ..).mp ha).1
      omega) (by have := even_columns div; rcases hp with rfl|rfl <;> tauto) z hz G cover
  · rw [if_neg div,Nat.add_zero]
    have h := optimal (sorted_column p k) ((z,z)::G) (by
      intro a ha
      change a∈z::z::members G
      rcases cover a ha with rfl|mem <;> simp [*])
    simpa only [charges,List.map_cons,List.sum_cons,max_self] using h

theorem distinguished_singleton {k z : Nat} (odd : z%2=1) (A B : List Pairing.Group)
    (cover : ∀ a∈leaves k,a=z ∨ grouped a A B) :
    charge k+(if k%4=0 then 1 else 0)≤z+total A B := by
  by_cases p : z%4=1
  · have a := singled 1 k z (by omega) A (by
      intro x hx
      obtain ⟨m,c⟩ := (in_column ..).mp hx
      exact (cover x m).imp_right (fun g => g.1 c)) (by omega)
    have b := optimal (sorted_column 3 k) B (by
      intro x hx
      obtain ⟨m,c⟩ := (in_column ..).mp hx
      exact ((cover x m).resolve_left (by omega)).2 c)
    unfold charge total
    omega
  · have b := singled 3 k z (by omega) B (by
      intro x hx
      obtain ⟨m,c⟩ := (in_column ..).mp hx
      exact (cover x m).imp_right (fun g => g.2 c)) (by omega)
    have a := optimal (sorted_column 1 k) A (by
      intro x hx
      obtain ⟨m,c⟩ := (in_column ..).mp hx
      exact ((cover x m).resolve_left (by omega)).1 c)
    unfold charge total
    omega

theorem entry_lower {k : Nat} (ks : List Nat) (adm : EvenAdmissible ks)
    (supp : (emissions 0 0 ks).toFinset=E k) :
    candidate k+1+2*(if k%4=0 then 1 else 0)≤1+length 0 ks := by
  obtain ⟨u,l,rfl,dest⟩ := from_even adm
  have labels (n : Nat) : n∈emissions 0 0 (enter u l) ↔ n∈E k := by
    rw [←supp,List.mem_toFinset]
  have ok : Valid (labelsAt k) u l := by
    intro a ha
    exact (shifted_E ..).mp ((labels _).mp ((enter_emits ..).mpr (Or.inr (Or.inr ⟨a,ha,rfl⟩))))
  have entry := (labels (u+1)).mp ((enter_emits ..).mpr (Or.inr (Or.inl rfl)))
  have nz : u≠0 := by
    rintro rfl
    rw [mem_E] at entry
    omega
  have leaf := ((vertex_iff k u).mp (ok _ (by simpa using vertex_emission 0 u l))).resolve_left nz
  have odd := ((leaf_iff ..).mp leaf).1
  obtain ⟨z,A,B,zero,residue,cost,groups⟩ := split_suffix l ok dest
  have cover (a) (ha : a∈leaves k) : a=z ∨ grouped a A B := by
    have ao := (leaf_iff ..).mp ha
    have hit := (labels (2+a)).mpr ((shifted_E ..).mpr ((label_iff ..).mpr (Or.inr (Or.inl ao))))
    rcases (enter_emits ..).mp hit with e|e|⟨x,hx,e⟩
    · omega
    · omega
    · obtain rfl : x=a := by omega
      exact groups _ hx ao.1
  have pay := distinguished_singleton (by omega : z%2=1) A B cover
  rw [enter_cost]
  unfold candidate
  unfold distance at cost
  omega

end
end HiddenDegree.LeafColumns
