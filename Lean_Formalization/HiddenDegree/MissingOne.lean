import HiddenDegree.ParallelCount

namespace HiddenDegree.Enumeration.Projected
open PolynomialFibers BitFamilies Walk
noncomputable section

/-- Exact maximum M, with actual cardinality one absent. -/
def missingOne (M : Nat) := (cappedSpectra M).filter (fun S => M∈S ∧ 1∉S)

theorem missing_even {M : Nat} {S : Finset Nat} (hit : S∈missingOne M) : parityOf S=0 := by
  obtain ⟨mem,_,no⟩ := Finset.mem_filter.mp hit
  obtain ⟨sub,r⟩ := (mem_cappedSpectra ..).mp mem
  have cap (a) (ha : a∈S) : a≤M := by have := Finset.mem_range.mp (sub ha); omega
  obtain ⟨_,⟨xs,_,_,rfl,_⟩,spec⟩ := (within_iff_degree (b := minimumDegree S r) r cap).mpr (by omega)
  have bit := (spec (parityOf S)).mp ((initial_run_mask ..).mpr (by simpa using vertex_emission (parityOf S) 0 xs))
  by_cases h : 0∈S
  · simp [parityOf,h]
  · simp [parityOf,h,no] at bit

def selectMissing (d M X : Nat) :=
  let high := X &&& stripe d (M-2)
  high ^^^ (high &&& stripe d 0)

private theorem selected (d M X P : Nat) :
    P∈addresses d (selectMissing d M X) ↔
      Packed.Has d X P ∧ P.testBit (M-2)=true ∧ P.testBit 0=false := by
  rw [addresses_iff]
  unfold Packed.Has
  by_cases small : P<2^d
  · have hi : (stripe d (M-2)).testBit P=P.testBit (M-2) :=
      Bool.eq_iff_iff.mpr (by rw [stripe_bit]; simp [small])
    have lo : (stripe d 0).testBit P=P.testBit 0 :=
      Bool.eq_iff_iff.mpr (by rw [stripe_bit]; simp [small])
    simp only [selectMissing,Nat.testBit_xor,Nat.testBit_and,hi,lo,small]
    cases X.testBit P <;> cases P.testBit (M-2) <;> cases P.testBit 0 <;> decide
  · simp [small]

private theorem bits_missing {M : Nat} (room : 3≤M) (S : Finset Nat) :
    ((project 0 (supportMask S)).testBit (M-2)=true ∧
      (project 0 (supportMask S)).testBit 0=false) ↔ M∈S ∧ 1∉S := by
  have a : label 0 (M-2)=M := by unfold label; split <;> omega
  have b : label 0 0=1 := rfl
  rw [project_bit,project_bit,a,b,support_bit,←Bool.not_eq_true,support_bit]

private theorem mask_spec {B : Nat} {S : Finset Nat} (h : ∀ n,B.testBit n=true ↔ n∈S) :
    B=supportMask S :=
  Nat.eq_of_testBit_eq (fun a => Bool.eq_iff_iff.mpr ((h a).trans (support_bit S a).symm))

theorem missing_count {M d b : Nat} (big : 3≤M) (space : 2*(M/2)≤d+1)
    (look : Nat → Nat → Nat) (word : Nat → Nat) (ok : upperCheck d 0 M b look word=true) :
    (missingOne M).card=ParallelCount.sweep d d (selectMissing d M (look b 1)) := by
  have pos : 0<d := by omega
  have fit : 0+2*(M/2)≤d+1 := by omega
  have rows := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have cover := upper_sound (by decide) pos fit look word ok
  have terminal {S : Finset Nat} (hit : S∈missingOne M) : Within 0 M b 1 (supportMask S) := by
    obtain ⟨sub,r⟩ := (mem_cappedSpectra ..).mp (Finset.mem_filter.mp hit).1
    have cap (a) (ha : a∈S) : a≤M := by have := Finset.mem_range.mp (sub ha); omega
    have par := missing_even hit
    have lim := Packed.degree_upper S r cap par cover
    rw [←par] at lim
    obtain ⟨B,run,support⟩ := (within_iff_degree r cap).mpr lim
    rwa [par,mask_spec support] at run
  rw [ParallelCount.sweep_eq_pop,pop_correct]
  apply Finset.card_bij (fun S _ => project 0 (supportMask S))
  · intro S hS
    exact (selected ..).mpr ⟨(check_sound (by decide) pos fit look rows b 1 _ le_rfl (by omega)).mpr
      ⟨_,terminal hS,rfl⟩,(bits_missing big S).mpr (Finset.mem_filter.mp hS).2⟩
  · intro S hS T hT eq
    have masks := terminal_injective (by decide) (terminal hS) (terminal hT) eq
    ext a; rw [←support_bit,←support_bit,masks]
  · intro P hP
    obtain ⟨yes,more⟩ := (selected ..).mp hP
    obtain ⟨B,run,proj⟩ := (check_sound (by decide) pos fit look rows b 1 _ le_rfl (by omega)).mp yes
    obtain ⟨S,r,cap,_,support⟩ := Packed.spectrum_of_terminal (ε := 0) (by decide) (by omega) run
    have eq : project 0 (supportMask S)=P := by rwa [←mask_spec support]
    refine ⟨S,Finset.mem_filter.mpr ⟨(mem_cappedSpectra ..).mpr ⟨?_,r⟩,(bits_missing big S).mp ?_⟩,eq⟩
    · intro x hx; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (cap x hx))
    · rwa [eq]

end
end HiddenDegree.Enumeration.Projected
