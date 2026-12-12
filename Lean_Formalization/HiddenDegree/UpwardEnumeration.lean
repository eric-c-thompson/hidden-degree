import HiddenDegree.CappedTerminal
import HiddenDegree.MaskClosure
import HiddenDegree.WalkRealizability

namespace HiddenDegree.Enumeration
open Walk
noncomputable section

def pushMask (ε i j mask : Nat) := (mask ||| 2^(ε+i+j)) ||| 2^(ε+2*j)

def Within (ε M b h mask : Nat) : Prop := ∃ ks, Legal ε M 0 ks ∧
    endpoint 0 ks=h ∧ (follow ε (initial ε) ks).mask=mask ∧ upward 0 ks≤b

theorem upward_append (h : Nat) (l k : List Nat) :
    upward h (l++k)=upward h l+upward (endpoint h l) k := by
  induction l generalizing h with
  | nil => simp [upward,endpoint]
  | cons i l ih => simp [upward,endpoint,ih,Nat.add_assoc]

/-- A transition either spends ascent or descends at zero ascent. Descending
height order therefore closes the current budget in a single pass. -/
theorem within_step (ε M b j mask : Nat) :
    Within ε M b j mask ↔ (j=0 ∧ mask=2^ε) ∨
      ∃ i B, Enabled ε M i j ∧ j-i≤b ∧ Within ε M (b-(j-i)) i B ∧ mask=pushMask ε i j B := by
  constructor
  · rintro ⟨ks,legal,endAt,em,up⟩
    rcases List.eq_nil_or_concat' ks with rfl | ⟨l,t,rfl⟩
    · exact Or.inl ⟨endAt.symm,em.symm⟩
    · rw [endpoint_append] at endAt; change t=j at endAt; subst t
      let i := endpoint 0 l
      obtain ⟨al,ok⟩ := (legal_append ..).mp legal
      have cap := ok.1
      rw [upward_append] at up
      change upward 0 l+(j-i+0)≤b at up
      refine Or.inr ⟨i,_,cap,by omega,⟨l,al,rfl,rfl,by omega⟩,?_⟩
      rw [follow_append] at em
      simp only [follow,next,follow_endpoint] at em
      exact em.symm
  · rintro (⟨rfl,rfl⟩ | ⟨i,B,allowed,small,⟨l,legal,endAt,em,up⟩,rfl⟩)
    · exact ⟨[],trivial,rfl,rfl,Nat.zero_le _⟩
    · refine ⟨l++[j],(legal_append ..).mpr ⟨legal,endAt ▸ ⟨allowed,trivial⟩⟩,by simp [endpoint_append,endpoint],?_,?_⟩
      · rw [follow_append]
        change (follow ε (initial ε) l).mask ||| 2^(ε+(follow ε (initial ε) l).height+j) ||| 2^(ε+2*j)=_
        rw [em,follow_endpoint]
        change B ||| 2^(ε+endpoint 0 l+j) ||| 2^(ε+2*j)=_
        rw [endAt]; rfl
      · rw [upward_append,endAt]; simp only [upward,Nat.add_zero]; omega

theorem height_bound {ε M b h mask} (run : Within ε M b h mask) : h≤M/2 := by
  rw [within_step] at run
  rcases run with ⟨rfl,_⟩ | ⟨_,_,allow,_,_,_⟩
  · omega
  · have cap := allow.1; omega

def rank (M b h : Nat) := (M/2+1)*b+(M/2-h)

theorem rank_decreases {ε M b i j} (within : i≤M/2) (edge : Enabled ε M i j) (cost : j-i≤b) :
    rank M (b-(j-i)) i < rank M b j := by
  have distinct := edge.2.1
  have bound := edge.1
  unfold rank
  by_cases lt : i<j
  · have less : b-(j-i)+1 ≤ b := by omega
    have mult := Nat.mul_le_mul_left (M/2+1) less
    rw [Nat.mul_add,Nat.mul_one] at mult
    omega
  · have gt : j < i := by omega
    rw [Nat.sub_eq_zero_of_le gt.le,Nat.sub_zero]
    omega

/-- A finite table can be checked by its local recurrence. The proof by rank
shows it computes the same exact supports as the legal-walk relation. -/
theorem table_correct {ε M limit : Nat} (table : Nat → Nat → Nat → Prop)
    (updates : ∀ b≤limit, ∀ j≤M/2, ∀ mask, table b j mask ↔ (j=0 ∧ mask=2^ε) ∨
      ∃ i≤M/2, ∃ B, Enabled ε M i j ∧ j-i≤b ∧ table (b-(j-i)) i B ∧ mask=pushMask ε i j B)
    (b j mask : Nat) (hb : b≤limit) (hj : j≤M/2) : table b j mask ↔ Within ε M b j mask := by
  generalize eq : rank M b j=k
  induction k using Nat.strong_induction_on generalizing b j mask with
  | h k ih =>
    rw [updates b hb j hj,within_step]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi,B,e,c,t,rest⟩
      exact ⟨i,B,e,c,(ih _ (eq ▸ rank_decreases hi e c) _ _ _ (by omega) hi rfl).mp t,rest⟩
    · rintro ⟨i,B,e,c,w,rest⟩
      have hi := height_bound w
      exact ⟨i,hi,B,e,c,(ih _ (eq ▸ rank_decreases hi e c) _ _ _ (by omega) hi rfl).mpr w,rest⟩

end
end HiddenDegree.Enumeration
