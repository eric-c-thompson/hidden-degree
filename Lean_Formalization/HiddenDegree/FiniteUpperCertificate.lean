import HiddenDegree.PackedTransitions
import HiddenDegree.TerminalBudgets

namespace HiddenDegree.Enumeration.Packed
open PolynomialFibers

def checkClosed (d ε M : Nat) (closed : Nat → Nat) : Bool :=
  (List.range (M/2+1)).all fun j => closed j == incoming d ε M (fun _ => closed) (M/2) j

/-- A closed family contains the masks of walks of arbitrary length and cost. -/
theorem checkClosed_sound {d ε M : Nat} (room : ε+2*(M/2)<d) (closed : Nat → Nat)
    (ok : checkClosed d ε M closed=true) {c j B : Nat} (w : Within ε M c j B) :
    Has d (closed j) B := by
  have enter {j B : Nat} (hj : j≤M/2) : Has d (incoming d ε M (fun _ => closed) (M/2) j) B →
      Has d (closed j) B := by
    have h := List.all_eq_true.mp ok j (List.mem_range.mpr (by omega))
    change (closed j == incoming d ε M (fun _ => closed) (M/2) j)=true at h
    rw [beq_iff_eq.mp h]
    exact id
  have init : Has d (closed 0) (2^ε) := enter (Nat.zero_le _) ((incoming_iff room _ _ _ _ (Nat.zero_le _)).mpr (Or.inl ⟨rfl,rfl⟩))
  have reached := invariant (ε := ε) (M := M) (fun i A => i≤M/2 ∧ Has d (closed i) A)
    ⟨Nat.zero_le _,init⟩ (by
      intro i A j old edge
      have cap := edge.1
      have hj : j≤M/2 := by omega
      exact ⟨hj,enter hj ((incoming_iff room _ _ _ _ hj).mpr
        (Or.inr ⟨i,old.1,A,edge,by omega,old.2,rfl⟩))⟩) w
  exact reached.2

def CoversAt (ε M b : Nat) := ∀ c B, Within ε M c (1-ε) B → Within ε M b (1-ε) B

def upperCheck (d ε M b : Nat) (look : Nat → Nat → Nat) (closed : Nat → Nat) :=
  checkRows d ε M b look && checkClosed d ε M closed &&
    ((closed (1-ε) ||| look b (1-ε)) == look b (1-ε))

theorem upper_sound {d ε M b : Nat} (room : ε+2*(M/2)<d) (look : Nat → Nat → Nat)
    (closed : Nat → Nat) (ok : upperCheck d ε M b look closed=true) : CoversAt ε M b := by
  obtain ⟨⟨rows,stable⟩,subset⟩ := (by simpa only [upperCheck,Bool.and_eq_true] using ok :
    (checkRows d ε M b look=true ∧ checkClosed d ε M closed=true) ∧ _)
  intro c B w
  have hi := height_bound w
  obtain ⟨small,member⟩ := checkClosed_sound room closed stable w
  apply (checkRows_sound room look rows b _ B le_rfl hi).mp
  refine ⟨small,?_⟩
  have same := congrArg (fun n : Nat => n.testBit B) (beq_iff_eq.mp subset)
  simpa only [Nat.testBit_or,member,Bool.true_or,eq_comm] using same

theorem degree_upper {M b e : Nat} (S : Finset Nat) (r : Realizable S) (cap : ∀ a∈S,a≤M)
    (which : parityOf S=e) (all : CoversAt e M b) : minimumDegree S r ≤ 2*b+e := by
  subst e
  let k := minimumDegree S r
  obtain ⟨B,w,spec⟩ := (within_iff_degree (b := k) r cap).mpr (by dsimp [k]; omega)
  exact (within_iff_degree r cap).mp ⟨B,all k B w,spec⟩

theorem extremal_upper {M d b0 b1 : Nat} (even : CoversAt 0 M b0) (odd : CoversAt 1 M b1)
    (h0 : 2*b0≤d) (h1 : 2*b1+1≤d) : extremalDegree M≤d := by
  apply extremalDegree_le
  intro S r within
  have cap (a : Nat) (ha : a∈S) : a≤M := by have := Finset.mem_range.mp (within ha); omega
  by_cases z : 0∈S
  · exact (degree_upper S r cap (by simp [parityOf,z]) even).trans h0
  · exact (degree_upper S r cap (by simp [parityOf,z]) odd).trans h1

end HiddenDegree.Enumeration.Packed
