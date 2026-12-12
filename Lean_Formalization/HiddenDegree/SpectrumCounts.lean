import HiddenDegree.ProjectedCaps

namespace HiddenDegree.Enumeration.Projected
open PolynomialFibers

private def bits : List Nat → Nat
  | [] => 0
  | k::ks => 2^k ||| bits ks

private theorem bits_spec (ks : List Nat) (a : Nat) :
    (bits ks).testBit a=true ↔ a∈ks := by
  induction ks with
  | nil => simp [bits]
  | cons k ks ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

noncomputable def supportMask (S : Finset Nat) := bits S.toList

theorem support_bit (S : Finset Nat) (a : Nat) :
    (supportMask S).testBit a=true ↔ a∈S := by simp [supportMask,bits_spec]

private theorem eq_support {B : Nat} {S : Finset Nat} (eq : ∀ a,B.testBit a=true ↔ a∈S) :
    B=supportMask S := Nat.eq_of_testBit_eq
      (fun a => Bool.eq_iff_iff.mpr ((eq a).trans (support_bit S a).symm))

noncomputable def paritySpectra (ε M : Nat) := (cappedSpectra M).filter (fun S => parityOf S=ε)

def addresses (d word : Nat) := (Finset.range (2^d)).filter (fun P => word.testBit P=true)

theorem addresses_iff (d word P : Nat) :
    P∈addresses d word ↔ Packed.Has d word P := by simp [addresses,Packed.Has]

theorem cardinality_of_checked {ε M d b : Nat} (he : ε≤1) (init : ε≤M) (pos : 0<d)
    (room : ε+2*(M/2)≤d+1) (dest : 1-ε≤M/2) (look : Nat → Nat → Nat) (word : Nat → Nat)
    (ok : upperCheck d ε M b look word=true) :
    (paritySpectra ε M).card=(addresses d (look b (1-ε))).card := by
  have rows : check d ε M b look=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have cover := upper_sound he pos room look word ok
  have isa {S : Finset Nat} : S∈paritySpectra ε M ↔ (∀ a∈S,a≤M) ∧ Realizable S ∧ parityOf S=ε := by
    simp only [paritySpectra,Finset.mem_filter,mem_cappedSpectra,Finset.subset_iff,Finset.mem_range]
    constructor
    · rintro ⟨⟨q,r⟩,p⟩; exact ⟨fun a ha => by have := q ha; omega,r,p⟩
    · rintro ⟨q,r,p⟩; exact ⟨⟨fun a ha => by have := q a ha; omega,r⟩,p⟩
  have terminal {S : Finset Nat} (hit : S∈paritySpectra ε M) : Within ε M b (1-ε) (supportMask S) := by
    obtain ⟨cap,r,par⟩ := isa.mp hit
    have lim := Packed.degree_upper S r cap par cover
    rw [←par] at lim
    obtain ⟨B,run,support⟩ := (within_iff_degree r cap).mpr lim
    rwa [par,eq_support support] at run
  apply Finset.card_bij (fun S _ => project ε (supportMask S))
  · intro S hS
    exact (addresses_iff ..).mpr ((check_sound he pos room look rows b _ _ le_rfl dest).mpr
      ⟨_,terminal hS,rfl⟩)
  · intro S hS T hT equal
    have masks := terminal_injective he (terminal hS) (terminal hT) equal
    ext a; rw [←support_bit,←support_bit,masks]
  · intro P hP
    obtain ⟨B,run,proj⟩ := (check_sound he pos room look rows b _ _ le_rfl dest).mp ((addresses_iff ..).mp hP)
    obtain ⟨S,r,cap,par,support⟩ := Packed.spectrum_of_terminal he init run
    exact ⟨S,isa.mpr ⟨cap,r,par⟩,by rwa [←eq_support support]⟩

/-- Round a cap down to the largest possible regular count of the given parity. -/
def peak (ε M : Nat) := ε+2*((M-ε)/2)

theorem within_peak {ε M b j B : Nat} (init : ε≤M) :
    Within ε (peak ε M) b j B ↔ Within ε M b j B := by
  constructor
  · apply enlarge
    unfold peak; omega
  · rintro ⟨ks,legal,dest,mask,up⟩
    have move (i : Nat) (l : List Nat) (ok : Legal ε M i l) : Legal ε (peak ε M) i l := by
      induction l generalizing i with
      | nil => trivial
      | cons k l ih =>
        have bound := ok.1.1
        exact ⟨⟨by unfold peak; omega,ok.1.2⟩,ih k ok.2⟩
    exact ⟨ks,move 0 ks legal,dest,mask,up⟩

theorem covers_peak {ε M b : Nat} (init : ε≤M) :
    Packed.CoversAt ε (peak ε M) b ↔ Packed.CoversAt ε M b := by
  constructor
  · intro all c B w; exact (within_peak init).mp (all c B ((within_peak init).mpr w))
  · intro all c B w; exact (within_peak init).mpr (all c B ((within_peak init).mp w))

end HiddenDegree.Enumeration.Projected
