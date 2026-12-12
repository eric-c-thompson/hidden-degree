import HiddenDegree.FiniteUpperCertificate
import HiddenDegree.PolynomialParity

namespace HiddenDegree.Enumeration.Packed
open PolynomialFibers Walk WalkRealization

theorem spectrum_of_terminal {ε M b B : Nat} (he : ε≤1) (init : ε≤M)
    (w : Within ε M b (1-ε) B) :
    ∃ S : Finset Nat, Realizable S ∧ (∀ a∈S,a≤M) ∧ parityOf S=ε ∧
      ∀ a,B.testBit a=true ↔ a∈S := by
  obtain ⟨ks,legal,dest,rfl,_⟩ := w
  let S := (emissions ε 0 ks).toFinset
  have conditions := (legal_iff (ε := ε) (h := 0) (by simpa using init) ks).mp legal
  have cap (a : Nat) (ha : a∈S) := conditions.2.2 a (List.mem_toFinset.mp ha)
  have par : parityOf S=ε := by
    rcases Nat.eq_zero_or_pos ε with rfl | hp
    · have z : 0∈S := List.mem_toFinset.mpr (by simpa using vertex_emission 0 0 ks)
      simp [parityOf,z]
    · obtain rfl : ε=1 := by omega
      have z : 0∉S := by simp [S,emissions_shift 1 0 ks]
      simp [parityOf,z]
  have bits (a : Nat) : (follow ε (initial ε) ks).mask.testBit a=true ↔ a∈S :=
    (initial_run_mask ε ks a).trans List.mem_toFinset.symm
  have rep : Represents S ks := by
    refine ⟨?_,?_⟩
    · by_cases z : 0∈S
      · rw [if_pos z]; obtain rfl : ε=0 := par.symm.trans (by simp [parityOf,z])
        exact ⟨dest,conditions.2.1 rfl⟩
      · rw [if_neg z]; obtain rfl : ε=1 := par.symm.trans (by simp [parityOf,z]); exact dest
    · change (emissions (parityOf S) 0 ks).toFinset=S
      rw [par]
  obtain ⟨p,_,sp⟩ := representing_polynomial rep
  exact ⟨S,⟨p,sp⟩,cap,par,bits⟩

theorem lower_of_first {ε M b B : Nat} (he : ε≤1) (init : ε≤M)
    (w : Within ε M b (1-ε) B) (first : 0<b → ¬Within ε M (b-1) (1-ε) B) :
    2*b+ε≤extremalDegree M := by
  obtain ⟨S,r,cap,par,spec⟩ := spectrum_of_terminal he init w
  have lower : 2*b+ε≤minimumDegree S r := by
    have modTwo : minimumDegree S r%2=ε := by
      by_cases z : 0∈S
      · obtain ⟨k,eq⟩ := (zero_mem_iff_even_minimumDegree r).mp z
        have val : ε=0 := par.symm.trans (by simp [parityOf,z])
        omega
      · obtain ⟨k,eq⟩ := Nat.not_even_iff_odd.mp (fun h => z ((zero_mem_iff_even_minimumDegree r).mpr h))
        have val : ε=1 := par.symm.trans (by simp [parityOf,z])
        omega
    by_contra! bad
    have pos : 0<b := by omega
    have lim : minimumDegree S r≤2*(b-1)+parityOf S := by rw [par]; omega
    obtain ⟨A,old,labels⟩ := (within_iff_degree r cap).mpr lim
    rw [par] at old
    have eq : A=B := Nat.eq_of_testBit_eq (fun i => Bool.eq_iff_iff.mpr ((labels i).trans (spec i).symm))
    exact first pos (eq ▸ old)
  exact lower.trans (minimumDegree_le_extremalDegree r (fun a ha => Finset.mem_range.mpr (by have := cap a ha; omega)))

theorem checked_lower {d ε M b B : Nat} (he : ε≤1) (init : ε≤M) (room : ε+2*(M/2)<d)
    (dest : 1-ε≤M/2) (look : Nat → Nat → Nat) (rows : checkRows d ε M b look=true)
    (here : Has d (look b (1-ε)) B) (fresh : 0<b → ¬Has d (look (b-1) (1-ε)) B) :
    2*b+ε≤extremalDegree M := lower_of_first he init
      ((checkRows_sound room look rows b _ B le_rfl dest).mp here)
      (fun pos old => fresh pos ((checkRows_sound room look rows (b-1) _ B (by omega) dest).mpr old))

end HiddenDegree.Enumeration.Packed
