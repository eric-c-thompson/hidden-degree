import HiddenDegree.WalkRealizability
import HiddenDegree.WalkLowerBound
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Finset.Dedup

/-! The lower inequality of Theorem 3.2 on the walk side, using the actual
root component. All ordered pairs are allowed in the minimum, including
coincident endpoints. The bill counts each distinct label exactly once. -/
namespace HiddenDegree.Walk

def witnessLengths (A : List Nat) (a : Nat) : Set Nat :=
  {d | ∃ x y, Reaches A 0 x ∧ Reaches A 0 y ∧ x+y = a ∧ distance x y = d}

noncomputable def witnessCost (A : List Nat) (a : Nat) : Nat := sInf (witnessLengths A a)

theorem witnessCost_attained {A : List Nat} (hr : OddWalkRealizable A) {a : Nat}
    (ha : a ∈ A) : witnessCost A a ∈ witnessLengths A a := by
  obtain ⟨x,y,hx,hy,he⟩ := ((root_component_criterion A).mp hr).2 a ha
  exact Nat.sInf_mem ⟨_, x, y, hx, hy, he, rfl⟩

theorem witnessCost_le {A : List Nat} {x y : Nat} (hx : Reaches A 0 x) (hy : Reaches A 0 y) :
    witnessCost A (x+y) ≤ distance x y :=
  Nat.sInf_le (s := witnessLengths A (x+y)) ⟨x,y,hx,hy,rfl,rfl⟩

theorem witnessCost_double {A : List Nat} {x : Nat} (hx : Reaches A 0 x) :
    witnessCost A (2*x) = 0 := by
  have hb := witnessCost_le hx hx
  simpa [distance, Nat.two_mul] using hb

noncomputable def independentWitnessCost (A : List Nat) : Nat :=
  bill (witnessCost A) A.toFinset.toList

theorem bill_positive (w : Nat → Nat) (as : List Nat) :
    bill w (as.filter (fun a => decide (0 < w a))) = bill w as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases h : 0 < w a
    · simpa [bill, h] using congrArg (w a + ·) ih
    · have z : w a = 0 := by omega
      simpa [bill, z] using ih

theorem compulsory_lower_bound {A ks : List Nat}
    (support : ∀ n, n ∈ emissions 0 0 ks ↔ n ∈ A) :
    independentWitnessCost A ≤ length 0 ks := by
  have h0 : 0 ∈ A := (support 0).mp (vertex_emission 0 0 ks)
  have reach := walk_vertices_reachable ks (show Reaches A 0 0 from .refl h0)
    (fun n => (support n).mp)
  unfold independentWitnessCost
  rw [← bill_positive]
  apply cover_lower_bound (tag := Nat.add) _ _ _ _ (A.toFinset.nodup_toList.filter _)
  · intro a ha
    obtain ⟨ha, hpos⟩ := List.mem_filter.mp ha
    have hm : a ∈ A := by simpa using ha
    apply tags_of_emission _ _ ((support a).mpr hm)
    · intro x hx eq
      have z := witnessCost_double (reach x hx)
      have p := of_decide_eq_true hpos
      rw [eq] at z
      omega
    · exact fun _ _ _ _ e => e
  · intro x y he
    obtain ⟨hx,hy,_⟩ := step_data 0 ks he
    exact witnessCost_le (reach x hx) (reach y hy)

/-- For a fixed sum, intervals represented by ordered pairs are nested.
This gives the compulsory-cut implication for each individual gap. -/
theorem shortest_interval_contained {x y u v : Nat} (hxy : x ≤ y) (huv : u ≤ v)
    (hs : x+y = u+v) (hc : distance x y ≤ distance u v) : u ≤ x ∧ y ≤ v := by
  unfold distance at hc
  omega

theorem compulsory_gap {x y u v j : Nat} (hxy : x ≤ y) (huv : u ≤ v)
    (hs : x+y = u+v) (hc : distance x y ≤ distance u v) (hj : x ≤ j ∧ j+1 ≤ y) :
    u ≤ j ∧ j+1 ≤ v := by
  obtain ⟨hl,hr⟩ := shortest_interval_contained hxy huv hs hc
  omega

end HiddenDegree.Walk
