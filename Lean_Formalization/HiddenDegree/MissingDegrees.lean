import HiddenDegree.MissingOne

namespace HiddenDegree.Enumeration.Projected
open PolynomialFibers BitFamilies Walk WalkRealization
noncomputable section

/-- Zero denotes an empty class in the supplementary output. A positive
value must be an attained maximum over that exact class. -/
def ClassMaximum (C : Finset (Finset Nat)) (v : Nat) : Prop :=
  (∀ S∈C, ∀ r : Realizable S, minimumDegree S r≤v) ∧
  (v=0 → C=∅) ∧ (0<v → ∃ S∈C, ∃ r : Realizable S, minimumDegree S r=v)

theorem empty_class : ClassMaximum ∅ 0 := by simp [ClassMaximum]

/-- Both bitmap encodings, before and after terminal projection, have
this interpretation for the exact maximum with label one excluded. -/
structure Selection (M d b : Nat) (f W : Nat → Nat) : Prop where
  complete : Packed.CoversAt 0 M b
  read : ∀ a≤b, ∀ P, Packed.Has d (W a) P ↔
    ∃ B, Within 0 M a 1 B ∧ B.testBit M=true ∧ B.testBit 1=false ∧ f B=P
  same : ∀ {n m A B}, Within 0 M n 1 A → Within 0 M m 1 B → f A=f B → A=B

private theorem eq_mask {B : Nat} {S : Finset Nat} (spec : ∀ i,B.testBit i=true ↔ i∈S) :
    B=supportMask S :=
  Nat.eq_of_testBit_eq (fun i => Bool.eq_iff_iff.mpr ((spec i).trans (support_bit S i).symm))

private theorem at_budget {M n : Nat} {S : Finset Nat} (h : S∈missingOne M) (r : Realizable S) :
    Within 0 M n 1 (supportMask S) ↔ minimumDegree S r≤2*n := by
  have sub := ((mem_cappedSpectra ..).mp (Finset.mem_filter.mp h).1).1
  have cap (a) (ha : a∈S) : a≤M := by have := Finset.mem_range.mp (sub ha); omega
  have goal := within_iff_degree (b := n) r cap
  rw [missing_even h,Nat.add_zero] at goal
  constructor
  · intro w; exact goal.mp ⟨_,w,support_bit S⟩
  · intro k
    obtain ⟨B,w,spec⟩ := goal.mpr k
    rwa [eq_mask spec] at w

private theorem terminal {M d b : Nat} {f W : Nat → Nat} (cert : Selection M d b f W)
    {S : Finset Nat} (hit : S∈missingOne M) : Within 0 M b 1 (supportMask S) := by
  obtain ⟨_,r⟩ := (mem_cappedSpectra ..).mp (Finset.mem_filter.mp hit).1
  exact cert.complete _ _ ((at_budget hit r (n := minimumDegree S r)).mpr (by omega))

private theorem from_mask {M n B : Nat} (w : Within 0 M n 1 B)
    (hi : B.testBit M=true) (lo : B.testBit 1=false) :
    ∃ S∈missingOne M,B=supportMask S := by
  obtain ⟨S,r,cap,_,spec⟩ := Packed.spectrum_of_terminal (ε := 0) (by decide) (by omega) w
  refine ⟨S,Finset.mem_filter.mpr ⟨(mem_cappedSpectra ..).mpr ⟨?_,r⟩,
    (spec M).mp hi,fun h => ?_⟩,eq_mask spec⟩
  · intro a ha; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (cap a ha))
  · have := (spec 1).mpr h; simp [lo] at this

private theorem selected_support {M d b n : Nat} {f W : Nat → Nat} (cert : Selection M d b f W)
    (nb : n≤b) {S : Finset Nat} (h : S∈missingOne M) :
    Packed.Has d (W n) (f (supportMask S)) ↔ Within 0 M n 1 (supportMask S) := by
  rw [cert.read n nb]
  constructor
  · rintro ⟨B,w,_,_,eq⟩
    rwa [cert.same w (terminal cert h) eq] at w
  · intro w
    obtain ⟨_,yes,no⟩ := Finset.mem_filter.mp h
    exact ⟨_,w,(support_bit ..).mpr yes,Bool.eq_false_iff.mpr (fun t => no ((support_bit ..).mp t)),rfl⟩

theorem selection_card {M d b : Nat} {f W : Nat → Nat} (cert : Selection M d b f W) :
    (missingOne M).card=ParallelCount.sweep d d (W b) := by
  rw [ParallelCount.sweep_eq_pop,pop_correct]
  apply Finset.card_bij (fun S _ => f (supportMask S))
  · intro S h
    exact (addresses_iff ..).mpr ((selected_support cert le_rfl h).mpr (terminal cert h))
  · intro S h T t eq
    have masks := cert.same (terminal cert h) (terminal cert t) eq
    ext i; rw [←support_bit,←support_bit,masks]
  · intro P hp
    obtain ⟨B,w,hi,lo,rfl⟩ := (cert.read _ le_rfl _).mp ((addresses_iff ..).mp hp)
    obtain ⟨S,h,eq⟩ := from_mask w hi lo
    exact ⟨S,h,by rw [eq]⟩

theorem selection_maximum {M d b k : Nat} {f W : Nat → Nat} (cert : Selection M d b f W)
    (pos : 0<k) (lim : k≤b) (top : (W b ||| W k)=W k)
    (new : (W k ||| W (k-1)) % 2^(2^d) ≠ W (k-1) % 2^(2^d)) :
    ClassMaximum (missingOne M) (2*k) := by
  have upper (S) (h : S∈missingOne M) (r : Realizable S) : minimumDegree S r≤2*k := by
    have bit := (selected_support cert le_rfl h).mpr (terminal cert h)
    have eq := congrArg (fun X : Nat => X.testBit (f (supportMask S))) top
    apply (at_budget h r).mp
    apply (selected_support cert lim h).mp
    exact ⟨bit.1,by simpa only [Nat.testBit_or,bit.2,Bool.true_or,eq_comm] using eq⟩
  refine ⟨upper,by omega,?_⟩
  intro _
  by_contra none
  apply new
  apply Nat.eq_of_testBit_eq
  intro P
  by_cases small : P<2^d
  · by_cases yes : (W k).testBit P=true
    · obtain ⟨B,w,hi,lo,eq⟩ := (cert.read _ lim P).mp ⟨small,yes⟩
      obtain ⟨S,h,rfl⟩ := from_mask w hi lo
      obtain ⟨_,r⟩ := (mem_cappedSpectra ..).mp (Finset.mem_filter.mp h).1
      have even : 0∈S := by
        have := missing_even h
        by_contra no; simp [parityOf,no] at this
      obtain ⟨j,ej⟩ := (zero_mem_iff_even_minimumDegree r).mp even
      have ne : minimumDegree S r ≠ 2*k := fun hEq => none ⟨S,h,r,hEq⟩
      have up := upper S h r
      have prev := (selected_support cert (n := k-1) (by omega) h).mpr ((at_budget h r).mpr (by omega))
      rw [eq] at prev
      simp [Nat.testBit_mod_two_pow,small,prev.2]
    · simp [Nat.testBit_mod_two_pow,small,Bool.eq_false_iff.mpr yes]
  · simp [Nat.testBit_mod_two_pow,small]

def selectBits (d i j X : Nat) :=
  let high := X &&& stripe d i
  high ^^^ (high &&& stripe d j)

private theorem select_spec (d i j X P : Nat) :
    Packed.Has d (selectBits d i j X) P ↔ Packed.Has d X P ∧ P.testBit i=true ∧ P.testBit j=false := by
  unfold Packed.Has
  by_cases small : P<2^d
  · have bit (k) : (stripe d k).testBit P=P.testBit k :=
      Bool.eq_iff_iff.mpr (by rw [stripe_bit]; simp [small])
    simp only [selectBits,Nat.testBit_xor,Nat.testBit_and,bit,small]
    cases X.testBit P <;> cases P.testBit i <;> cases P.testBit j <;> decide
  · simp [small]

theorem packed_selection {M d b : Nat} (big : 2≤M) (space : 0+2*(M/2)<d)
    (look : Nat → Nat → Nat) (closed : Nat → Nat) (ok : Packed.upperCheck d 0 M b look closed=true) :
    Selection M d b id (fun a => selectBits d M 1 (look a 1)) := by
  have rows := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  refine ⟨Packed.upper_sound space look closed ok,?_,fun _ _ h => h⟩
  intro a le P
  rw [select_spec,Packed.checkRows_sound space look rows a 1 P le (by omega)]
  simp

theorem projected_selection {M d b : Nat} (big : 3≤M) (space : 0+2*(M/2)≤d+1)
    (look : Nat → Nat → Nat) (closed : Nat → Nat) (ok : upperCheck d 0 M b look closed=true) :
    Selection M d b (project 0) (fun a => selectBits d (M-2) 0 (look a 1)) := by
  have rows := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have pos : 0<d := by omega
  refine ⟨upper_sound (by decide) pos space look closed ok,?_,fun a b h => terminal_injective (by decide) a b h⟩
  intro a le P
  rw [select_spec,check_sound (by decide) pos space look rows a 1 P le (by omega)]
  have eq : label 0 (M-2)=M := by unfold label; split <;> omega
  constructor
  · rintro ⟨⟨B,w,rfl⟩,hi,lo⟩
    rw [project_bit,eq] at hi
    rw [project_bit] at lo
    exact ⟨B,w,hi,lo,rfl⟩
  · rintro ⟨B,w,hi,lo,rfl⟩
    exact ⟨⟨B,w,rfl⟩,by rw [project_bit,eq,hi],by rw [project_bit]; exact lo⟩

end
end HiddenDegree.Enumeration.Projected
