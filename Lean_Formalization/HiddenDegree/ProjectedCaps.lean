import HiddenDegree.ProjectedCertificate

namespace HiddenDegree.Enumeration.Projected
open Walk PolynomialFibers

theorem enlarge {ε m M b h B : Nat} (le : m≤M) (w : Within ε m b h B) : Within ε M b h B := by
  have lift (i : Nat) (ks : List Nat) (old : Legal ε m i ks) : Legal ε M i ks := by
    induction ks generalizing i with
    | nil => trivial
    | cons j ks ih => exact ⟨⟨old.1.1.trans le,old.1.2⟩,ih j old.2⟩
  obtain ⟨ks,legal,e,mask,up⟩ := w
  exact ⟨ks,lift _ _ legal,e,mask,up⟩

theorem address_bound {ε m B : Nat} (hm : 2≤m) :
    project ε B<2^(m-1) ↔ ∀ a,B.testBit a=true → a≤m := by
  constructor
  · intro small a yes
    by_contra! large
    have idx : label ε (a-2)=a := by simp [label,show a-2≠0 by omega]; omega
    have has : (project ε B).testBit (a-2)=true := by rw [project_bit,idx]; exact yes
    have bound := Nat.ge_two_pow_of_testBit has
    have order := Nat.pow_le_pow_right (by decide : 0<2) (show m-1≤a-2 by omega)
    omega
  · intro cap
    by_contra! big
    obtain ⟨k,hk,set⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow big
    rw [project_bit,label,if_neg (show k≠0 by omega)] at set
    have := cap _ set
    omega

theorem legal_mask_bound {ε m b j B : Nat} (init : ε≤m) (w : Within ε m b j B) :
    ∀ a,B.testBit a=true → a≤m := by
  obtain ⟨ks,legal,_,rfl,_⟩ := w
  intro a set
  exact ((legal_iff (ε := ε) (h := 0) (by simpa using init) ks).mp legal).2.2 a ((initial_run_mask ..).mp set)

/-- Keeping the low addresses selects exactly the terminal supports below the smaller cap. -/
def trim (m X : Nat) := X % 2^(2^(m-1))

theorem trim_bit (m X P : Nat) :
    (trim m X).testBit P=true ↔ P<2^(m-1) ∧ X.testBit P=true := by
  simp [trim,Nat.testBit_mod_two_pow]

theorem smaller_upper {ε M m d b limit : Nat} (he : ε≤1) (hm : 2≤m) (le : m≤M) (hb : b≤limit)
    (pos : 0<d) (space : ε+2*(M/2)≤d+1) (look : Nat → Nat → Nat) (word : Nat → Nat)
    (rows : check d ε M limit look=true) (stable : closedCheck d ε M word=true)
    (cover : trim m (word (1-ε)) ||| look b (1-ε)=look b (1-ε)) : Packed.CoversAt ε m b := by
  intro c B w
  have init : ε≤m := by omega
  have all := legal_mask_bound init w
  have address := (address_bound (ε := ε) hm).mpr all
  have big := enlarge le w
  obtain ⟨small,member⟩ := closed_sound he pos space word stable big
  have low := (trim_bit ..).mpr ⟨address,member⟩
  have eq := congrArg (fun X : Nat => X.testBit (project ε B)) cover
  have here : Packed.Has d (look b (1-ε)) (project ε B) :=
    ⟨small,by simpa only [Nat.testBit_or,low,Bool.true_or,eq_comm] using eq⟩
  obtain ⟨A,path,id⟩ := (check_sound he pos space look rows b _ _ hb (height_bound big)).mp here
  exact restrict_cap init all (terminal_injective he path big id ▸ path)

theorem smaller_lower {ε M m d b limit P : Nat} (he : ε≤1) (hm : 2≤m) (le : m≤M) (hb : b≤limit)
    (pos : 0<d) (space : ε+2*(M/2)≤d+1) (dest : 1-ε≤M/2) (look : Nat → Nat → Nat)
    (rows : check d ε M limit look=true) (small : P<2^(m-1)) (here : Packed.Has d (look b (1-ε)) P)
    (fresh : 0<b → ¬Packed.Has d (look (b-1) (1-ε)) P) : 2*b+ε≤extremalDegree m := by
  obtain ⟨B,path,rfl⟩ := (check_sound he pos space look rows b _ _ hb dest).mp here
  have init : ε≤m := by omega
  apply Packed.lower_of_first he init (restrict_cap init ((address_bound hm).mp small) path)
  intro hp old
  exact fresh hp ((check_sound he pos space look rows (b-1) _ _ (by omega) dest).mpr ⟨B,enlarge le old,rfl⟩)

end HiddenDegree.Enumeration.Projected
