import HiddenDegree.ProjectedCertificate

namespace HiddenDegree.Enumeration.Projected

/-- Each budget row can be checked as a separate logical declaration,
so the kernel can discard temporary bitmaps between reductions. -/
def rowCheck (d ε M : Nat) (look : Nat → Nat → Nat) (n : Nat) :=
  (List.range (M/2+1)).all fun j => look n j == combine d ε M look n j

theorem first_row {d ε M : Nat} {look : Nat → Nat → Nat}
    (h : rowCheck d ε M look 0=true) : check d ε M 0 look=true := by
  simpa only [check,List.range_succ,List.range_zero,List.nil_append,List.all_cons,
    List.all_nil,Bool.and_true,rowCheck] using h

theorem add_row {d ε M n : Nat} {look : Nat → Nat → Nat}
    (h : check d ε M n look=true) (next : rowCheck d ε M look (n+1)=true) :
    check d ε M (n+1) look=true := by
  change ((List.range (n+1+1)).all (rowCheck d ε M look))=true
  rw [List.range_succ,List.all_append,List.all_cons,List.all_nil,next]
  change (check d ε M n look && (true && true)) = true
  simp [h]

theorem assemble {d ε M b : Nat} {look : Nat → Nat → Nat} {closed : Nat → Nat}
    (rows : check d ε M b look=true) (stable : closedCheck d ε M closed=true)
    (terminal : ((closed (1-ε) ||| look b (1-ε)) == look b (1-ε))=true) :
    upperCheck d ε M b look closed=true := by
  unfold upperCheck
  rw [rows,stable,terminal]
  rfl

/-- A terminal bit present now and absent at the previous budget is
enough. Reduction need not compute the position of that bit. -/
theorem lower_by_difference {ε M d b : Nat} (he : ε≤1) (init : ε≤M) (pos : 0<d)
    (space : ε+2*(M/2)≤d+1) (dest : 1-ε≤M/2) (look : Nat → Nat → Nat)
    (rows : check d ε M b look=true)
    (different : (look b (1-ε) ||| look (b-1) (1-ε)) % 2^(2^d) ≠
      look (b-1) (1-ε) % 2^(2^d)) : 2*b+ε≤PolynomialFibers.extremalDegree M := by
  by_contra bad
  apply different
  apply Nat.eq_of_testBit_eq
  intro P
  by_cases small : P<2^d
  · by_cases here : (look b (1-ε)).testBit P=true
    · have prev : (look (b-1) (1-ε)).testBit P=true := by
        by_contra no
        exact bad (checked_lower he init pos space dest look rows (P := P) ⟨small,here⟩
          (fun _ h => no h.2))
      simp [Nat.testBit_mod_two_pow,small,prev]
    · simp [Nat.testBit_mod_two_pow,small,Bool.eq_false_iff.mpr here]
  · simp [Nat.testBit_mod_two_pow,small]

end HiddenDegree.Enumeration.Projected
