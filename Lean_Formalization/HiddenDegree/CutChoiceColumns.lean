import HiddenDegree.CutParallelCoverage

namespace HiddenDegree.CutChoiceColumns
open CutParallelGates Enumeration.Projected

/-- A block identifies an exceptional reachable set and heights on which
to branch. Ignoring a height only relaxes the subsequent upper bound. -/
abbrev Block := Nat × List Nat

def pack (n : Nat) (f : Block → Nat) : List Block → Nat
  | [] => 0
  | b::bs => (f b % 2^n) ||| (pack n f bs <<< n)

/-- The same bit index works simultaneously for every column. -/
theorem locate {n j : Nat} (hj : j<n) {b : Block} {bs : List Block} (mem : b∈bs) :
    ∃ i<bs.length*n,∀ f : Block → Nat,(pack n f bs).testBit i=(f b).testBit j := by
  induction bs with
  | nil => simp at mem
  | cons a bs ih =>
    rw [List.length_cons,Nat.succ_mul]
    rcases List.mem_cons.mp mem with rfl|rest
    · refine ⟨j,by omega,fun f => ?_⟩
      simp [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,hj,Nat.not_le.mpr hj]
    · obtain ⟨i,hi,col⟩ := ih rest
      refine ⟨n+i,by omega,fun f => ?_⟩
      simp [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,col]

noncomputable def choiceCode (d : Nat) (cs : List Nat) (U : Finset Nat) :=
  supportMask (((cs.filter (fun x => x∈U)).map (fun x => cs.idxOf x)).toFinset) % 2^d

theorem choice_bit {d : Nat} {cs : List Nat} (small : cs.length≤d) (U : Finset Nat)
    {x : Nat} (hx : x∈cs) :
    (choiceCode d cs U).testBit (cs.idxOf x)=true ↔ x∈U := by
  have lt := lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hx) small
  simp only [choiceCode,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
    lt,true_and,support_bit,List.mem_toFinset,List.mem_map,List.mem_filter]
  exact ⟨fun ⟨y,⟨hy,mem⟩,eq⟩ => (List.idxOf_inj hy hx).mp eq ▸ mem,
    fun mem => ⟨x,⟨hx,mem⟩,rfl⟩⟩

/-- The bit for a listed height records whether the actual formal height
is inaccessible. An unlisted height never forbids a mixed sum, and its
double is always provisionally allowed. -/
def selected (d x : Nat) (b : Block) :=
  if x∈b.2 then BitFamilies.stripe d (b.2.idxOf x) else 0

def permitted (d x : Nat) (b : Block) :=
  if x∈b.2 then BitFamilies.stripe d (b.2.idxOf x) else full d

def vertex (r w h d x : Nat) (b : Block) :=
  if x∈V r ((h <<< w) ||| b.1) then full d else 0

def top (d : Nat) (bs : List Block) := 2^(bs.length*2^d)-1

theorem columns {r w h d : Nat} {b : Block} {bs : List Block} (mem : b∈bs)
    (small : b.2.length≤d) (U : Finset Nat) :
    ∃ i, (top d bs).testBit i=true ∧
      (∀ x,(pack (2^d) (vertex r w h d x) bs).testBit i=true ↔ x∈V r ((h <<< w) ||| b.1)) ∧
      (∀ x,(pack (2^d) (selected d x) bs).testBit i=true → x∈U) ∧
      (∀ x∈U,(pack (2^d) (permitted d x) bs).testBit i=true) := by
  have hj : choiceCode d b.2 U < 2^d := Nat.mod_lt _ (by positivity)
  obtain ⟨i,hi,col⟩ := locate hj mem
  refine ⟨i,by simp [top,Nat.testBit_two_pow_sub_one,hi],?_,?_,?_⟩
  · intro x
    rw [col]; unfold vertex
    split <;> simp_all only [full_bit hj,Nat.zero_testBit,Bool.false_eq_true,iff_self]
  · intro x hx
    rw [col] at hx
    by_cases hc : x∈b.2
    · rw [selected,if_pos hc,BitFamilies.stripe_bit] at hx
      exact (choice_bit small U hc).mp hx.2
    · simp [selected,hc] at hx
  · intro x hx
    rw [col]
    by_cases hc : x∈b.2
    · rw [permitted,if_pos hc,BitFamilies.stripe_bit]
      exact ⟨hj,(choice_bit small U hc).mpr hx⟩
    · simp [permitted,hc,full_bit hj]

end HiddenDegree.CutChoiceColumns
