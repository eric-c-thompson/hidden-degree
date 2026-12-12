import HiddenDegree.EvenLeafLower
import HiddenDegree.OddLeafDegree

namespace HiddenDegree.LeafColumns
open PolynomialFibers Walk WalkRealization
noncomputable section

theorem E_test (k n : Nat) : n∈E k ↔
    n=0 ∨ n=2 ∨ (n%2=1 ∧ 3≤n ∧ n≤2*k+1) ∨ (n%4=0 ∧ n≤4*k) := by
  rw [mem_E]
  constructor
  · rintro (h|h|⟨j,h,p,e⟩) <;> omega
  · rintro (h|h|h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n/2,by omega,by omega,by omega⟩)
    · by_cases z : n=0
      · exact Or.inl z
      · exact Or.inr (Or.inr ⟨n/4,by omega,by omega,by omega⟩)

def evenCandidate (k : Nat) := candidate k+1+2*(if k%4=0 then 1 else 0)
def additional (k : Nat) := [2*k+2,2*k+6,1,2*k+4,2*k+8,1]

private theorem extra_length (k : Nat) : length 1 (additional k)=8*k+24 := by
  simp only [additional,length,distance]
  omega

private theorem extra_support {k : Nat} (n : Nat) :
    (n∈E k ∨ n∈emissions 0 1 (additional k)) ↔ n∈E (k+4) := by
  simp only [additional,emissions,List.mem_cons,List.not_mem_nil,or_false,E_test]
  omega

private theorem concat_cost (h : Nat) (xs ys : List Nat) :
    length h (xs++ys)=length h xs+length (endpoint h xs) ys := by
  induction xs generalizing h with
  | nil => simp [length,endpoint]
  | cons j js ih => simp [length,endpoint,ih,Nat.add_assoc]

def Attains (k : Nat) := ∃ xs,EvenAdmissible xs ∧
    (emissions 0 0 xs).toFinset=E k ∧ 1+length 0 xs=evenCandidate k

theorem append_four {k : Nat} (att : Attains k) : Attains (k+4) := by
  obtain ⟨xs,⟨endAt,positive⟩,supp,cost⟩ := att
  refine ⟨xs++additional k,⟨?_,?_⟩,?_,?_⟩
  · rw [endpoint_append,endAt]; rfl
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact positive x h
    · simp only [additional,List.mem_cons,List.not_mem_nil,or_false] at h
      omega
  · ext n
    rw [List.mem_toFinset,mem_emissions_append,endAt,←List.mem_toFinset,supp]
    exact extra_support n
  · rw [concat_cost,endAt,extra_length]
    unfold evenCandidate at cost ⊢
    rw [four_more,show (k+4)%4=k%4 by omega]
    omega

theorem attaining_walk {k : Nat} (pos : 0<k) : Attains k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k≤4
    · interval_cases k
      · refine ⟨[2,1],by norm_num [EvenAdmissible,endpoint],?_,by decide⟩
        ext n; simp only [List.mem_toFinset,emissions,List.mem_cons,List.not_mem_nil,or_false,E_test]; omega
      · refine ⟨[2,1,4,1],by norm_num [EvenAdmissible,endpoint],?_,by decide⟩
        ext n; simp only [List.mem_toFinset,emissions,List.mem_cons,List.not_mem_nil,or_false,E_test]; omega
      · refine ⟨[4,1,2,6,1],by norm_num [EvenAdmissible,endpoint],?_,by decide⟩
        ext n; simp only [List.mem_toFinset,emissions,List.mem_cons,List.not_mem_nil,or_false,E_test]; omega
      · refine ⟨[2,1,6,1,4,8,1],by norm_num [EvenAdmissible,endpoint],?_,by decide⟩
        ext n; simp only [List.mem_toFinset,emissions,List.mem_cons,List.not_mem_nil,or_false,E_test]; omega
    obtain ⟨n,rfl⟩ : ∃ n,k=n+4 := ⟨k-4,by omega⟩
    exact append_four (ih n (by omega) (by omega))

theorem realized_even {k : Nat} (pos : 0<k) : Realizable (E k) := by
  obtain ⟨xs,adm,supp,_⟩ := attaining_walk pos
  have zero : 0∈E k := Finset.mem_insert_self ..
  exact (realizable_iff_represents ..).mpr ⟨xs,by simpa only [Represents,if_pos zero] using And.intro adm supp⟩

theorem even_formula {k : Nat} (pos : 0<k) :
    minimumDegree (E k) (realized_even pos)=F k+1+2*(if k%4=0 then 1 else 0) := by
  have zero : 0∈E k := Finset.mem_insert_self ..
  rw [degree_eq_candidate]
  apply le_antisymm
  · obtain ⟨xs,adm,supp,cost⟩ := attaining_walk pos
    have rep : Represents (E k) xs := by simpa only [Represents,if_pos zero] using And.intro adm supp
    obtain ⟨p,deg,sp⟩ := representing_polynomial rep
    exact (minimumDegree_le _ p sp).trans_eq (deg.trans cost)
  · obtain ⟨xs,adm,supp,le⟩ := PolynomialSweep.minimumDegree_walk (realized_even pos)
    simp only [if_pos zero] at adm supp
    exact (entry_lower xs adm (Finset.ext (fun a => List.mem_toFinset.trans (supp a)))).trans le

end
end HiddenDegree.LeafColumns
