import HiddenDegree.UpwardEnumeration

namespace HiddenDegree.Enumeration
open Walk PolynomialFibers
noncomputable section

/-- A finite family stable under every legal update overapproximates walks
of all lengths, including those whose ascent exceeds the enumerated budget. -/
theorem invariant {ε M : Nat} (T : Nat → Nat → Prop) (start : T 0 (2^ε))
    (close : ∀ i B j, T i B → Enabled ε M i j → T j (pushMask ε i j B))
    {b j B : Nat} (w : Within ε M b j B) : T j B := by
  generalize eq : rank M b j=k
  induction k using Nat.strong_induction_on generalizing b j B with
  | h k ih =>
    rcases (within_step ..).mp w with ⟨rfl,rfl⟩ | ⟨i,A,e,c,prior,rfl⟩
    · exact start
    · apply close i A j _ e
      exact ih _ (eq ▸ rank_decreases (height_bound prior) e c) prior rfl

theorem within_iff_degree {S : Finset Nat} (r : Realizable S) {M b : Nat} (cap : ∀ a∈S,a≤M) :
    (∃ mask, Within (parityOf S) M b (1-parityOf S) mask ∧
      ∀ n,mask.testBit n=true ↔ n∈S) ↔ minimumDegree S r ≤ 2*b+parityOf S := by
  classical
  let ε := parityOf S
  have he : ε≤1 := by dsimp [ε,parityOf]; split <;> decide
  obtain ⟨attained,lower⟩ := minimum_terminal r cap
  constructor
  · rintro ⟨mask,⟨ks,legal,e,bits,up⟩,spec⟩
    have deg := terminal_degree_upward he e
    have live := (states_iff ε M (initial ε) (follow ε (initial ε) ks) ks.length).mpr ⟨ks,rfl,legal,rfl⟩
    have member : 1+length 0 ks∈terminalCosts M S :=
      ⟨_,_,live,(follow_endpoint ..).trans e,by simp [follow_cost,initial],by rwa [bits]⟩
    exact (lower member).trans (by change 1+length 0 ks≤2*b+ε; omega)
  · intro bound
    obtain ⟨k,out,where',height,degree,labels⟩ := attained
    obtain ⟨ks,_,legal,rfl⟩ := (states_iff ..).mp where'
    have e : endpoint 0 ks=1-ε := (follow_endpoint ..).symm.trans height
    have deg := terminal_degree_upward he e
    simp only [follow_cost,initial,Nat.zero_add] at degree
    refine ⟨_,⟨ks,legal,e,rfl,?_⟩,labels⟩
    change minimumDegree S r≤2*b+ε at bound
    omega

theorem exact_height_cap {ε M : Nat} (init : ε≤M) (j : Nat) :
    ε+2*j≤M ↔ j≤(M-ε)/2 := by omega

/-- Premarking the terminal label leaves the full terminal mask unchanged. -/
theorem premark {ε : Nat} (ks : List Nat) (dest : endpoint 0 ks=1-ε) :
    (follow ε (initial ε) ks).mask ||| 2^(ε+2*(1-ε))=(follow ε (initial ε) ks).mask := by
  have head (h : Nat) (l : List Nat) : ε+2*endpoint h l ∈emissions ε h l := by
    induction l generalizing h with
    | nil => simp [endpoint,emissions]
    | cons t ts ih => simp [endpoint,emissions,ih t]
  have yes := head 0 ks
  rw [dest] at yes
  have present := (initial_run_mask ..).mpr yes
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : ε+2*(1-ε)=i
  · subst i; simp [Nat.testBit_or,Nat.testBit_two_pow,present]
  · simp [Nat.testBit_or,Nat.testBit_two_pow,e]

end
end HiddenDegree.Enumeration
