import HiddenDegree.ProjectedRecurrence
import HiddenDegree.FiniteLowerCertificate

namespace HiddenDegree.Enumeration.Projected
open PolynomialFibers

def closedCheck (d ε M : Nat) (word : Nat → Nat) :=
  (List.range (M/2+1)).all fun j => word j == combine d ε M (fun _ => word) (M/2) j

theorem closed_sound {ε M d : Nat} (he : ε≤1) (pos : 0<d) (space : ε+2*(M/2)≤d+1)
    (word : Nat → Nat) (ok : closedCheck d ε M word=true) {c j B : Nat} (w : Within ε M c j B) :
    Packed.Has d (word j) (project ε B) := by
  have enter {j P : Nat} (hj : j≤M/2) : Packed.Has d (combine d ε M (fun _ => word) (M/2) j) P →
      Packed.Has d (word j) P := by
    have h := List.all_eq_true.mp ok j (List.mem_range.mpr (by omega))
    change (word j == combine d ε M (fun _ => word) (M/2) j)=true at h
    rw [beq_iff_eq.mp h]; exact id
  have init : Packed.Has d (word 0) (project ε (2^ε)) := by
    rw [seed he]
    exact enter (Nat.zero_le _) ((combine_iff pos space _ _ _ _ (Nat.zero_le _)).mpr (Or.inl ⟨rfl,rfl⟩))
  have result := invariant (ε := ε) (M := M) (fun i A => i≤M/2 ∧ Packed.Has d (word i) (project ε A))
    ⟨Nat.zero_le _,init⟩ (by
      intro i A j old edge
      have bound := edge.1
      have hj : j≤M/2 := by omega
      exact ⟨hj,enter hj ((combine_iff pos space _ _ _ _ hj).mpr
        (Or.inr ⟨i,old.1,_,edge,by omega,old.2,project_push ..⟩))⟩) w
  exact result.2

def upperCheck (d ε M b : Nat) (look : Nat → Nat → Nat) (word : Nat → Nat) :=
  check d ε M b look && closedCheck d ε M word &&
    ((word (1-ε) ||| look b (1-ε)) == look b (1-ε))

theorem upper_sound {ε M d b : Nat} (he : ε≤1) (pos : 0<d) (space : ε+2*(M/2)≤d+1)
    (look : Nat → Nat → Nat) (word : Nat → Nat) (ok : upperCheck d ε M b look word=true) :
    Packed.CoversAt ε M b := by
  obtain ⟨⟨rows,stable⟩,sub⟩ := (by simpa only [upperCheck,Bool.and_eq_true] using ok :
    (check d ε M b look=true ∧ closedCheck d ε M word=true) ∧ _)
  intro c B w
  obtain ⟨small,yes⟩ := closed_sound he pos space word stable w
  have same := congrArg (fun n : Nat => n.testBit (project ε B)) (beq_iff_eq.mp sub)
  have member : Packed.Has d (look b (1-ε)) (project ε B) :=
    ⟨small,by simpa only [Nat.testBit_or,yes,Bool.true_or,eq_comm] using same⟩
  obtain ⟨A,path,eq⟩ := (check_sound he pos space look rows b _ _ le_rfl (height_bound w)).mp member
  exact terminal_injective he path w eq ▸ path

theorem checked_lower {ε M d b P : Nat} (he : ε≤1) (init : ε≤M) (pos : 0<d)
    (space : ε+2*(M/2)≤d+1) (dest : 1-ε≤M/2) (look : Nat → Nat → Nat)
    (rows : check d ε M b look=true) (here : Packed.Has d (look b (1-ε)) P)
    (fresh : 0<b → ¬Packed.Has d (look (b-1) (1-ε)) P) : 2*b+ε≤extremalDegree M := by
  obtain ⟨B,w,eq⟩ := (check_sound he pos space look rows b _ _ le_rfl dest).mp here
  apply Packed.lower_of_first he init w
  intro hp prev
  exact fresh hp ((check_sound he pos space look rows (b-1) _ _ (by omega) dest).mpr ⟨B,prev,eq⟩)

theorem restrict_cap {ε M m b h B : Nat} (init : ε≤m) (bound : ∀ a,B.testBit a=true → a≤m)
    (w : Within ε M b h B) : Within ε m b h B := by
  obtain ⟨ks,legal,dest,rfl,up⟩ := w
  by_cases nil : ks=[]
  · subst ks; exact ⟨[],trivial,dest,rfl,up⟩
  have start : ε≤M := by
    cases ks with
    | nil => contradiction
    | cons j js => have e := legal.1.1; omega
  obtain ⟨move,even,_⟩ := (legal_iff (ε := ε) (h := 0) (by simpa using start) ks).mp legal
  refine ⟨ks,(legal_iff (ε := ε) (h := 0) (by simpa using init) ks).mpr ⟨move,even,?_⟩,dest,rfl,up⟩
  exact fun a ha => bound a ((initial_run_mask ..).mpr ha)

end HiddenDegree.Enumeration.Projected
