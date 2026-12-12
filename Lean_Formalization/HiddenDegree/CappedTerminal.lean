import HiddenDegree.FiniteEnumeration
import HiddenDegree.WalkRealization

namespace HiddenDegree.Enumeration
open PolynomialFibers Walk WalkRealization
noncomputable section

/-- Delete repeated adjacent heights, preserving all emissions and travel. -/
def moving (h : Nat) : List Nat → List Nat
  | [] => []
  | k::ks => if h=k then moving k ks else k::moving k ks

theorem moving_spec (ε h : Nat) (ks : List Nat) :
    Nonstationary h (moving h ks) ∧ endpoint h (moving h ks)=endpoint h ks ∧
    length h (moving h ks)=length h ks ∧
    (∀ a, a∈emissions ε h (moving h ks) ↔ a∈emissions ε h ks) ∧
    (∀ a∈moving h ks,a∈ks) := by
  induction ks generalizing h with
  | nil => simp [moving,Nonstationary]
  | cons k ks ih =>
    obtain ⟨N,E,L,S,sub⟩ := ih k
    by_cases eq : h=k
    · subst h; rw [moving,if_pos rfl]
      exact ⟨N,E,L.trans (omit_stationary_length ..).symm,fun a => (S a).trans (omit_stationary_emissions ..).symm,
        fun _ h => List.mem_cons_of_mem _ (sub _ h)⟩
    · rw [moving,if_neg eq]
      refine ⟨⟨eq,N⟩,E,by simp only [length,L],?_,?_⟩
      · intro a; simp only [emissions,List.mem_cons,S]
      · intro a ha; exact (List.mem_cons.mp ha).elim (fun e => List.mem_cons.mpr (.inl e))
          (fun h => List.mem_cons_of_mem _ (sub a h))

def parityOf (S : Finset Nat) : Nat := if 0∈S then 0 else 1

def terminalCosts (M : Nat) (S : Finset Nat) : Set Nat := {d | ∃ t, ∃ out∈states (parityOf S) M (initial (parityOf S)) t,
    out.height=1-parityOf S ∧ d=1+out.cost ∧ ∀ n,out.mask.testBit n=true ↔ n∈S}

theorem terminal_costs_iff {M : Nat} {S : Finset Nat} (cap : ∀ a∈S,a≤M) (d : Nat) :
    d∈terminalCosts M S ↔ ∃ ks, Represents S ks ∧ d=1+length 0 ks := by
  classical
  constructor
  · rintro ⟨t,s,hs,hh,rfl,mask⟩
    obtain ⟨ks,_,legal,finish,cost,labels⟩ := (terminal_iff (parityOf S) M t s.cost (·∈S)).mp ⟨s,hs,hh,rfl,mask⟩
    have support : (emissions (parityOf S) 0 ks).toFinset=S := Finset.ext (fun a => List.mem_toFinset.trans (labels a))
    refine ⟨ks,⟨?_,support⟩,by rw [cost]⟩
    by_cases z : 0∈S
    · rw [if_pos z]; simp only [parityOf,z,if_true,Nat.sub_zero] at finish legal
      exact ⟨finish,((legal_iff (ε := 0) (h := 0) (by omega) ks).mp legal).2.1 rfl⟩
    · rw [if_neg z]; simpa [parityOf,z,OddAdmissible] using finish
  · rintro ⟨ks,⟨adm,supp⟩,rfl⟩
    let ε := parityOf S
    obtain ⟨N,E,L,Sup,sub⟩ := moving_spec ε 0 ks
    have every (a) : a∈emissions ε 0 ks ↔ a∈S := by
      change a∈emissions (if 0∈S then 0 else 1) 0 ks ↔ a∈S
      exact List.mem_toFinset.symm.trans (Finset.ext_iff.mp supp a)
    have init := cap _ ((every _).mp (vertex_emission ε 0 ks))
    have ends : endpoint 0 (moving 0 ks)=1-ε ∧ (ε=0 → ∀ z∈moving 0 ks,0<z) := by
      by_cases z : 0∈S
      · rw [if_pos z] at adm; exact ⟨by simpa [ε,parityOf,z,E] using adm.1,fun _ a ha => adm.2 a (sub _ ha)⟩
      · rw [if_neg z] at adm; exact ⟨by simpa [ε,parityOf,z,E,OddAdmissible] using adm,by simp [ε,parityOf,z]⟩
    have legal := (legal_iff (ε := ε) (h := 0) init (moving 0 ks)).mpr
      ⟨N,ends.2,fun a ha => cap a ((every a).mp ((Sup a).mp ha))⟩
    obtain ⟨out,mem,ht,hc,hm⟩ := (terminal_iff ε M (moving 0 ks).length (length 0 ks) (·∈S)).mpr
      ⟨_,rfl,legal,ends.1,L,fun a => (Sup a).trans (every a)⟩
    exact ⟨_,out,mem,ht,by rw [hc],hm⟩

/-- The state-space recurrence computes the actual least polynomial degree
on every inclusive cap containing the target support. -/
theorem minimum_terminal {M : Nat} {S : Finset Nat} (r : Realizable S) (cap : ∀ a∈S,a≤M) :
    IsLeast (terminalCosts M S) (minimumDegree S r) := by
  obtain ⟨ks,adm,labels,cost⟩ := PolynomialSweep.minimumDegree_walk r
  have rep : Represents S ks := ⟨adm,Finset.ext (fun n => List.mem_toFinset.trans (labels n))⟩
  obtain ⟨p,deg,spec⟩ := representing_polynomial rep
  have bound := minimumDegree_le r p spec
  refine ⟨(terminal_costs_iff cap _).mpr ⟨ks,rep,by omega⟩,?_⟩
  intro d mem
  obtain ⟨js,h,rfl⟩ := (terminal_costs_iff cap _).mp mem
  obtain ⟨q,dq,sq⟩ := representing_polynomial h
  exact (minimumDegree_le r q sq).trans_eq dq

theorem smaller_cap {m M : Nat} {S : Finset Nat} (le : m≤M) (cap : ∀ a∈S,a≤m) :
    terminalCosts m S=terminalCosts M S := by
  ext d; rw [terminal_costs_iff cap,terminal_costs_iff (fun a ha => (cap a ha).trans le)]

end
end HiddenDegree.Enumeration
