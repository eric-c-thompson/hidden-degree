import HiddenDegree.MaskEntry
import HiddenDegree.ShortWitness

/-! Section 5. Cost minima for the increasing-mask computation.

A table records the budgets for which a state is attainable. At each new
mask, take the least first-arrival cost at each possible entry height,
then add the shortest upward distance inside this mask. This recurrence
reads the completed table only at strictly smaller numerical masks. -/

namespace HiddenDegree.Enumeration.MaskShortestPaths
open Walk PolynomialFibers

def mark (a : Nat) (s : State) : State := {s with mask := s.mask ||| 2^a}

theorem follow_mark (ε a : Nat) (s : State) (xs : List Nat) :
    follow ε (mark a s) xs = mark a (follow ε s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih =>
    have commute : next ε (mark a s) j = mark a (next ε s j) := by
      simp only [next,mark,State.mk.injEq,true_and,and_true]
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_or]
      grind
    rw [follow,commute,ih,follow]

/-- Premarking the obligatory label before processing any edge preserves
the entire completed state, including both height and cost. -/
theorem same_terminal {ε : Nat} (xs : List Nat) (dest : endpoint 0 xs = 1-ε) :
    follow ε (mark (ε+2*(1-ε)) (initial ε)) xs = follow ε (initial ε) xs := by
  rw [follow_mark]
  unfold mark
  rw [premark xs dest]

abbrev Table := Nat → Nat → Nat → Prop

def Arrival (ε M : Nat) (T : Table) (B i a : Nat) : Prop :=
  (i = 0 ∧ B = 2^ε ∧ a = 0) ∨
    ∃ A < B, ∃ h u, T u h A ∧ Enabled ε M h i ∧
      pushMask ε h i A = B ∧ a = u + (i-h)

/-- A path whose endpoints have mask B stays in B by constant_mask_prefix. -/
def Inside (ε M B i j c : Nat) : Prop :=
  ∃ xs, Legal ε M i xs ∧ endpoint i xs = j ∧
    (follow ε ⟨i,B,0⟩ xs).mask = B ∧ upward i xs = c

def Least (P : Nat → Prop) (n : Nat) : Prop :=
  P n ∧ ∀ m, P m → n ≤ m

def Close (ε M : Nat) (T : Table) (b j B : Nat) : Prop :=
  ∃ i a c, Least (Arrival ε M T B i) a ∧ Least (Inside ε M B i j) c ∧ a+c ≤ b

private theorem choose_min {P : Nat → Prop} {m : Nat} (w : P m) :
    ∃ n, Least P n ∧ n ≤ m := by
  classical
  have h : ∃ n, P n := ⟨m,w⟩
  exact ⟨Nat.find h, ⟨Nat.find_spec h,fun _ hn => Nat.find_min' h hn⟩,Nat.find_min' h w⟩

private theorem extend {ε M B i j k c : Nat} (path : Inside ε M B i j c)
    (edge : Enabled ε M j k) (same : pushMask ε j k B = B) :
    Inside ε M B i k (c+(k-j)) := by
  obtain ⟨xs,ok,last,bits,cost⟩ := path
  refine ⟨xs++[k], (legal_append ..).mpr ⟨ok,by rw [last]; exact ⟨edge,trivial⟩⟩,
    by simp [endpoint_append,endpoint], ?_, ?_⟩
  · rw [follow_append]
    change pushMask ε (follow ε ⟨i,B,0⟩ xs).height k (follow ε ⟨i,B,0⟩ xs).mask = B
    rw [bits,follow_endpoint]
    change pushMask ε (endpoint i xs) k B = B
    rwa [last]
  · rw [upward_append,last,cost]
    simp [upward]

/-- Split at the last strict mask increase. Zero-cost descents are
included in the induction by using the ascent-height rank. -/
theorem split_last {ε M b j B : Nat} (w : Within ε M b j B) :
    ∃ i a c, Arrival ε M (Within ε M) B i a ∧ Inside ε M B i j c ∧ a+c ≤ b := by
  generalize eq : rank M b j = n
  induction n using Nat.strong_induction_on generalizing b j B with
  | h n ih =>
    rcases (within_step ..).mp w with ⟨rfl,rfl⟩ | ⟨h,A,e,le,prev,rfl⟩
    · exact ⟨0,0,0,Or.inl ⟨rfl,rfl,rfl⟩,⟨[],trivial,rfl,rfl,rfl⟩,Nat.zero_le _⟩
    have inc : A ≤ pushMask ε h j A := Nat.le_trans Nat.left_le_or Nat.left_le_or
    rcases inc.eq_or_lt with same | strict
    · obtain ⟨i,a,c,arr,path,cost⟩ := ih _ (eq ▸ rank_decreases (height_bound prev) e le) prev rfl
      rw [← same]
      exact ⟨i,a,c+(j-h),arr,extend path e same.symm,by omega⟩
    · exact ⟨j,b-(j-h)+(j-h),0,Or.inr ⟨A,strict,h,_,prev,e,rfl,rfl⟩,
        ⟨[],trivial,rfl,rfl,rfl⟩,by omega⟩

private theorem reached {ε M B i a : Nat} (arr : Arrival ε M (Within ε M) B i a) :
    Within ε M a i B := by
  rw [within_step]
  rcases arr with ⟨rfl,rfl,rfl⟩ | ⟨A,_,h,u,old,e,push,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨h,A,e,by omega,by simpa using old,push.symm⟩

theorem close_iff (ε M b j B : Nat) : Close ε M (Within ε M) b j B ↔ Within ε M b j B := by
  constructor
  · rintro ⟨i,a,c,arr,path,le⟩
    obtain ⟨xs,valid,last,bits,cost⟩ := reached arr.1
    obtain ⟨ys,ok,stop,same,dist⟩ := path.1
    refine ⟨xs++ys,(legal_append ..).mpr ⟨valid,by rwa [last]⟩,
      by rwa [endpoint_append,last],?_,by rw [upward_append,last,dist]; omega⟩
    rw [follow_append]
    have ht : i = (follow ε (initial ε) xs).height := by
      rw [follow_endpoint]
      exact last.symm
    have suffix := suffix_dominance (ε:=ε) (M:=M) (s:=⟨i,B,0⟩)
      (t:=follow ε (initial ε) xs) ht bits.symm (Nat.zero_le _) ys (by rwa [← ht])
    exact suffix.2.2.1.symm.trans same
  · intro w
    obtain ⟨i,a,c,arr,path,le⟩ := split_last w
    obtain ⟨a',ma,la⟩ := choose_min arr
    obtain ⟨c',mc,lc⟩ := choose_min path
    exact ⟨i,a',c',ma,mc,by omega⟩

/-- Any table obtained by the successive shortest-path closures agrees
with the legal prefix recurrence, including unreachable states. -/
theorem table_iff (ε M : Nat) (T : Table)
    (update : ∀ b j B, T b j B ↔ Close ε M T b j B) (b j B : Nat) :
    T b j B ↔ Within ε M b j B := by
  induction B using Nat.strong_induction_on generalizing b j with
  | h B ih =>
    have agree : Arrival ε M T B = Arrival ε M (Within ε M) B := by
      funext i a
      apply propext
      unfold Arrival
      apply or_congr_right
      constructor
      · rintro ⟨A,lt,h,u,t,e,p,c⟩
        exact ⟨A,lt,h,u,(ih A lt u h).mp t,e,p,c⟩
      · rintro ⟨A,lt,h,u,t,e,p,c⟩
        exact ⟨A,lt,h,u,(ih A lt u h).mpr t,e,p,c⟩
    rw [update,← close_iff ε M b j B]
    unfold Close
    rw [agree]

theorem terminal_iff {S : Finset Nat} (r : Realizable S) {M b : Nat} (cap : ∀ a∈S,a≤M)
    (T : Table) (update : ∀ u i A, T u i A ↔ Close (parityOf S) M T u i A) :
    (∃ mask, T b (1-parityOf S) mask ∧ (∀ n, mask.testBit n = true ↔ n∈S)) ↔
      minimumDegree S r ≤ 2*b+parityOf S := by
  simp only [table_iff _ _ T update,within_iff_degree r cap]

end HiddenDegree.Enumeration.MaskShortestPaths
