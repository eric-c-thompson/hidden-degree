import HiddenDegree.RootedTransfer

/-! Exhaustive rooted path prefixes in the supplementary transfer check. -/
namespace HiddenDegree.RootedPrefixCensus
open RootedPaths

def word (n : Nat) (f : Nat → Nat) := (List.range (n+1)).map f
def entry (xs : List Nat) (i : Nat) := xs[i]?.getD 0

private theorem entry_word {n i : Nat} (f : Nat → Nat) (hi : i≤n) :
    entry (word n f) i=f i := by
  have h : i < (word n f).length := by simpa [word] using Nat.lt_succ_of_le hi
  unfold entry
  rw [List.getElem?_eq_getElem h]
  simp [word]

/-- The indices cover exactly the prefix, with an edge indexed by its left endpoint. -/
def Allowed (R n : Nat) (f : Nat → Nat) : Prop :=
  f 0=0 ∧ (∀ i : Fin (n+1), f i≤R) ∧
  (∀ i j : Fin (n+1), f i=f j → i=j) ∧
  ∀ i j : Fin (n+1), i.val+1<j.val →
    (∀ k : Fin (n+1), f i+f j≠2*f k) ∧
    (∀ k : Fin n, f i+f j≠f k+f (k.val+1))

instance (R n : Nat) (f : Nat → Nat) : Decidable (Allowed R n f) := by
  unfold Allowed
  infer_instance

def sequence {R n f} (ok : Allowed R n f) : Sequence R n where
  x := f
  origin := ok.1
  bound i hi := ok.2.1 ⟨i,by omega⟩
  injective i hi j hj eq := congrArg Fin.val (ok.2.2.1 ⟨i,by omega⟩ ⟨j,by omega⟩ eq)
  exclude i hi j hj far := by
    have h := ok.2.2.2 ⟨i,by omega⟩ ⟨j,by omega⟩ far
    exact ⟨fun k hk => h.1 ⟨k,by omega⟩,fun k hk => h.2 ⟨k,hk⟩⟩

private theorem accepted {R n} (s : Sequence R n) {f : Nat → Nat}
    (eq : ∀ i≤n,f i=s.x i) : Allowed R n f := by
  refine ⟨(eq 0 (Nat.zero_le _)).trans s.origin,?_,?_,?_⟩
  · intro i
    rw [eq i (by omega)]
    exact s.bound i (by omega)
  · intro i j same
    rw [eq i (by omega),eq j (by omega)] at same
    exact Fin.ext (s.injective _ (by omega) _ (by omega) same)
  · intro i j far
    rw [eq i (by omega),eq j (by omega)]
    have h := s.exclude i (by omega) j (by omega) far
    exact ⟨fun k => by rw [eq k (by omega)]; exact h.1 k (by omega),
      fun k => by rw [eq k (by omega),eq (k.val+1) (by omega)]; exact h.2 k k.isLt⟩

def rows (R : Nat) : Nat → Finset (List Nat)
  | 0 => {[0]}
  | n+1 => ((rows R n).biUnion fun xs =>
      (Finset.range (R+1)).image fun a => xs++[a]).filter fun xs => Allowed R (n+1) (entry xs)

private def shorten {R n} (s : Sequence R (n+1)) : Sequence R n where
  x := s.x
  origin := s.origin
  bound _ hi := s.bound _ (by omega)
  injective _ hi _ hj := s.injective _ (by omega) _ (by omega)
  exclude _ hi _ hj far := by
    have h := s.exclude _ (by omega) _ (by omega) far
    exact ⟨fun k hk => h.1 k (by omega), fun k hk => h.2 k (by omega)⟩

theorem complete {R n} (s : Sequence R n) : word n s.x∈rows R n := by
  induction n with
  | zero => simp [word,rows,s.origin]
  | succ n ih =>
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨_,ih (shorten s),Finset.mem_image.mpr
      ⟨s.x (n+1),Finset.mem_range.mpr (by have := s.bound (n+1) (by omega); omega),?_⟩⟩,
      accepted s (fun _ h => entry_word _ h)⟩
    simp [word,List.range_succ,shorten]

private theorem size {R n xs} (h : xs∈rows R n) : xs.length=n+1 := by
  induction n generalizing xs with
  | zero => simpa [rows] using congrArg List.length (Finset.mem_singleton.mp h)
  | succ n ih =>
    obtain ⟨ys,hy,z⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp z
    simp [ih hy]

theorem sound {R n xs} (h : xs∈rows R n) :
    ∃ s : Sequence R n, word n s.x=xs := by
  have eq := size h
  have ok : Allowed R n (entry xs) := by
    cases n with
    | zero =>
      have singleton : xs=[0] := Finset.mem_singleton.mp h
      subst xs
      simp [Allowed,entry,Fin.forall_fin_succ]
    | succ n => exact (Finset.mem_filter.mp h).2
  refine ⟨sequence ok,List.ext_getElem (by simp [word,eq]) ?_⟩
  intro i hi hi'
  simp [word,sequence,entry,List.getElem?_eq_getElem hi']

open private length_le from HiddenDegree.RootedPaths

theorem empty_above {R n} (long : R<n) : rows R n=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro xs mem
  obtain ⟨s,_⟩ := sound mem
  exact (Nat.not_le_of_lt long) (length_le s)

/-- Repeated sums at the first and third edges are permitted and still give a valid ladder. -/
def collision : Sequence 9 3 :=
  sequence (R := 9) (n := 3) (f := entry [0,9,2,7]) (by decide)

theorem repeated_sum : collision.x 0+collision.x 1=collision.x 2+collision.x 3 := by decide

theorem transfer {R n} (s : Sequence R n) (hn : 0<n) :
    (∀ a∈EvenShadow.augmentedSpectrum (LadderHeights.labels (centers s).v n) ((centers s).v n),
      a≤1408*(R+1)+10) ∧
    (R:ℤ)*n ≤ PositiveDefect.defect (LadderHeights.realizable (centers s))
      (LadderDistance.center_reached (centers s) (Nat.le_refl n)) :=
  ⟨fun _ h => LadderTravel.cap _ h,(RootedTransfer.excess s hn).le⟩

end HiddenDegree.RootedPrefixCensus
