import HiddenDegree.TerminalProjection
import HiddenDegree.PackedTransitions

namespace HiddenDegree.Enumeration.Projected
open BitFamilies

def Can (ε M b j P : Nat) := ∃ B, Within ε M b j B ∧ project ε B=P

theorem seed {ε : Nat} (he : ε≤1) : project ε (2^ε)=0 := by interval_cases ε <;> decide

theorem can_step {ε M : Nat} (he : ε≤1) (b j P : Nat) :
    Can ε M b j P ↔ (j=0 ∧ P=0) ∨ ∃ i≤M/2, ∃ A, Enabled ε M i j ∧ j-i≤b ∧
      Can ε M (b-(j-i)) i A ∧ P=push ε i j A := by
  constructor
  · rintro ⟨B,w,rfl⟩
    rcases (within_step ..).mp w with ⟨rfl,rfl⟩ | ⟨i,B,e,c,old,rfl⟩
    · exact Or.inl ⟨rfl,seed he⟩
    · exact Or.inr ⟨i,height_bound old,_,e,c,⟨B,old,rfl⟩,project_push ..⟩
  · rintro (⟨rfl,rfl⟩ | ⟨i,_,A,e,c,⟨B,old,rfl⟩,rfl⟩)
    · exact ⟨_,(within_step ..).mpr (Or.inl ⟨rfl,rfl⟩),seed he⟩
    · exact ⟨_,(within_step ..).mpr (Or.inr ⟨i,B,e,c,old,rfl⟩),project_push ..⟩

theorem table_exact {ε M limit : Nat} (he : ε≤1) (T : Nat → Nat → Nat → Prop)
    (update : ∀ b≤limit, ∀ j≤M/2, ∀ P, T b j P ↔ (j=0 ∧ P=0) ∨
      ∃ i≤M/2, ∃ A, Enabled ε M i j ∧ j-i≤b ∧ T (b-(j-i)) i A ∧ P=push ε i j A)
    (b j P : Nat) (hb : b≤limit) (hj : j≤M/2) : T b j P ↔ Can ε M b j P := by
  generalize eq : rank M b j=k
  induction k using Nat.strong_induction_on generalizing b j P with
  | h k ih =>
    rw [update b hb j hj,can_step he]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi,A,e,c,h,rfl⟩
      exact ⟨i,hi,A,e,c,(ih _ (eq ▸ rank_decreases hi e c) _ _ _ (by omega) hi rfl).mp h,rfl⟩
    · rintro ⟨i,hi,A,e,c,h,rfl⟩
      exact ⟨i,hi,A,e,c,(ih _ (eq ▸ rank_decreases hi e c) _ _ _ (by omega) hi rfl).mpr h,rfl⟩

def insert (d ε a X : Nat) := match index ε a with
  | some i => insertLabel d i X
  | none => X

theorem insert_iff {d ε a X B : Nat} (fit : ∀ k,index ε a=some k → k<d) :
    Packed.Has d (insert d ε a X) B ↔ ∃ A, Packed.Has d X A ∧ B=mark ε a A := by
  cases ix : index ε a with
  | none => simp [insert,mark,ix]
  | some k =>
    simp only [insert,mark,ix,Packed.Has,insert_bit]
    constructor
    · rintro ⟨lt,_,A,yes,eq⟩
      exact ⟨A,⟨lt_of_le_of_lt (eq ▸ Nat.left_le_or) lt,yes⟩,eq.symm⟩
    · rintro ⟨A,⟨lt,yes⟩,rfl⟩
      have bound := Nat.or_lt_two_pow lt (Nat.pow_lt_pow_right (by decide : 1<2) (fit k ix))
      exact ⟨bound,bound,A,yes,rfl⟩

theorem fits {a d ε : Nat} (pos : 0<d) (cap : a≤d+1) (k : Nat) (ix : index ε a=some k) : k<d := by
  have eq := (index_iff ..).mp ix
  unfold label at eq
  split at eq <;> omega

def combine (d ε M : Nat) (look : Nat → Nat → Nat) (b j : Nat) :=
  (if j=0 then 1 else 0) ||| Packed.merge (fun i =>
    if Enabled ε M i j ∧ j-i≤b then insert d ε (ε+2*j) (insert d ε (ε+i+j) (look (b-(j-i)) i)) else 0)
    (List.range (M/2+1))

theorem combine_iff {d ε M : Nat} (pos : 0<d) (space : ε+2*(M/2)≤d+1)
    (look : Nat → Nat → Nat) (b j P : Nat) (hj : j≤M/2) :
    Packed.Has d (combine d ε M look b j) P ↔ (j=0 ∧ P=0) ∨
      ∃ i≤M/2, ∃ A, Enabled ε M i j ∧ j-i≤b ∧ Packed.Has d (look (b-(j-i)) i) A ∧ P=push ε i j A := by
  have base : (if j=0 then 1 else 0 : Nat).testBit P=true ↔ j=0 ∧ P=0 := by
    by_cases h : j=0
    · subst j
      rw [if_pos rfl]
      change (2^0:Nat).testBit P=true ↔ (0:Nat)=0 ∧ P=0
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      omega
    · simp [h]
  simp only [Packed.Has,combine,Nat.testBit_or,Bool.or_eq_true,base,Packed.merge_bit,List.mem_range]
  constructor
  · rintro ⟨small,h | ⟨i,hi,z⟩⟩
    · exact Or.inl h
    · split at z
      next e =>
        obtain ⟨mid,hmid,rfl⟩ := (insert_iff (fits pos (by omega))).mp ⟨small,z⟩
        obtain ⟨A,hA,rfl⟩ := (insert_iff (fits pos (by omega))).mp hmid
        exact Or.inr ⟨i,by omega,A,e.1,e.2,hA,rfl⟩
      next => simp at z
  · rintro (⟨rfl,rfl⟩ | ⟨i,hi,A,e,c,hA,rfl⟩)
    · exact ⟨Nat.two_pow_pos _,Or.inl ⟨rfl,rfl⟩⟩
    · have inner := (insert_iff (ε := ε) (a := ε+i+j) (fits pos (by omega))).mpr ⟨A,hA,rfl⟩
      have outer := (insert_iff (ε := ε) (a := ε+2*j) (fits pos (by omega))).mpr ⟨_,inner,rfl⟩
      exact ⟨outer.1,Or.inr ⟨i,by omega,by rw [if_pos ⟨e,c⟩]; exact outer.2⟩⟩

def check (d ε M b : Nat) (look : Nat → Nat → Nat) :=
  (List.range (b+1)).all fun n => (List.range (M/2+1)).all fun j => look n j == combine d ε M look n j

theorem check_sound {ε M d bound : Nat} (he : ε≤1) (pos : 0<d) (space : ε+2*(M/2)≤d+1)
    (look : Nat → Nat → Nat) (ok : check d ε M bound look=true) (b j P : Nat)
    (hb : b≤bound) (hj : j≤M/2) : Packed.Has d (look b j) P ↔ Can ε M b j P := by
  apply table_exact he (fun n i s => Packed.Has d (look n i) s) _ b j P hb hj
  intro n hn i hi s
  have v := List.all_eq_true.mp (List.all_eq_true.mp ok n (List.mem_range.mpr (by omega))) i (List.mem_range.mpr (by omega))
  change (look n i == combine d ε M look n i)=true at v
  conv_lhs => change Packed.Has d (look n i) s; rw [beq_iff_eq.mp v]
  exact combine_iff pos space look n i s hi

end HiddenDegree.Enumeration.Projected
