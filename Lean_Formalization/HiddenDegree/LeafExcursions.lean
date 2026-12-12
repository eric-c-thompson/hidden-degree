import HiddenDegree.LeafColumns

namespace HiddenDegree.LeafColumns
open Pairing Walk
noncomputable section

def grouped (a : Nat) (A B : List Pairing.Group) :=
    (a%4=1 → a∈members A) ∧ (a%4=3 → a∈members B)

def total (A B : List Pairing.Group) := (charges A).sum+(charges B).sum

/-- In a suffix starting above zero, z is the last leaf before the first
return. It is charged separately from the complete subsequent excursions. -/
def Split (h : Nat) (xs : List Nat) :=
  ∃ z A B, (z=0 ↔ h=0) ∧ z%4=h%4 ∧
    2*total A B+distance h z+z≤length h xs ∧
    ∀ a∈emissions 0 h xs,a%2=1 → a=z ∨ grouped a A B

private theorem add_pair {x y : Nat} (odd : x%2=1) (same : y%4=x%4)
    (A B : List Pairing.Group) :
    ∃ U V, total U V=total A B+max x y ∧
      ∀ a, a=x ∨ a=y ∨ grouped a A B → grouped a U V := by
  by_cases p : x%4=1
  · refine ⟨(x,y)::A,B,?_,?_⟩
    · simp only [total,charges,List.map_cons,List.sum_cons]; omega
    · intro a h
      change (a%4=1 → a∈x::y::members A) ∧ _
      rcases h with rfl|rfl|⟨ha,hb⟩
      · exact ⟨fun _ => by simp,by intro; omega⟩
      · exact ⟨fun _ => by simp,by intro; omega⟩
      · exact ⟨fun e => by simp [ha e],hb⟩
  · refine ⟨A,(x,y)::B,?_,?_⟩
    · simp only [total,charges,List.map_cons,List.sum_cons]; omega
    · intro a h
      change _ ∧ (a%4=3 → a∈x::y::members B)
      rcases h with rfl|rfl|⟨ha,hb⟩
      · exact ⟨by intro; omega,fun _ => by simp⟩
      · exact ⟨by intro; omega,fun _ => by simp⟩
      · exact ⟨ha,fun e => by simp [hb e]⟩

theorem split_suffix {k h : Nat} (xs : List Nat) (ok : Valid (labelsAt k) h xs)
    (dest : endpoint h xs=0) : Split h xs := by
  induction xs generalizing h with
  | nil =>
    change h=0 at dest
    subst h
    refine ⟨0,[],[],Iff.rfl,rfl,by decide,?_⟩
    intro a ha
    simp [emissions] at ha
    omega
  | cons j js ih =>
    have hh := (vertex_iff k h).mp (ok _ (by simp [emissions]))
    have vj : 2*j∈emissions 0 j js := by simpa using vertex_emission 0 j js
    have jj := (vertex_iff k j).mp (ok _ (by simp [emissions,vj]))
    have edge : h+j∈labelsAt k := ok _ (by simp [emissions])
    have tail : Valid (labelsAt k) j js := fun n hn => ok n (by simp [emissions,hn])
    obtain ⟨z,A,B,zero,same,cost,cover⟩ := ih tail dest
    have next (a) (ha : a∈emissions 0 h (j::js)) (odd : a%2=1) :
        a=h+j ∨ a=z ∨ grouped a A B := by
      simp only [emissions,Nat.zero_add,List.mem_cons] at ha
      rcases ha with e|e|ha
      · omega
      · exact Or.inl e
      · exact Or.inr (cover a ha odd)
    by_cases at0 : j=0
    · subst j
      have zz := zero.mpr rfl
      refine ⟨h,A,B,Iff.rfl,rfl,?_,?_⟩
      · simp only [length,distance] at cost ⊢; omega
      · intro a ha odd
        rcases next a ha odd with e|e|g
        · exact Or.inl (by omega)
        · omega
        · exact Or.inr g
    have jl := jj.resolve_left at0
    have jo := ((leaf_iff ..).mp jl).1
    by_cases root : h=0
    · subst h
      obtain ⟨U,V,amt,group⟩ := add_pair jo same A B
      refine ⟨0,U,V,Iff.rfl,rfl,?_,?_⟩
      · simp only [length,distance] at cost ⊢; omega
      · intro a ha odd
        apply Or.inr
        apply group
        simpa only [Nat.zero_add] using next a ha odd
    · have hl := hh.resolve_left root
      have ho := ((leaf_iff ..).mp hl).1
      have eq := (leaf_clique hl jl).mp edge
      refine ⟨z,A,B,by omega,by omega,?_,?_⟩
      · simp only [length,distance] at cost ⊢; omega
      · intro a ha odd
        exact (next a ha odd).resolve_left (by omega)

theorem length_lower {k : Nat} (xs : List Nat) (closed : OddAdmissible xs)
    (supp : ∀ n,n∈emissions 0 0 xs ↔ n∈labelsAt k) :
    2*charge k≤length 0 xs := by
  obtain ⟨z,A,B,zero,_,cost,cover⟩ :=
    split_suffix xs (k := k) (h := 0) (fun n => (supp n).mp) closed
  have zz := zero.mpr rfl
  have leaf (a : Nat) (h : a∈leaves k) : grouped a A B := by
    have odd := ((leaf_iff ..).mp h).1
    have mem : a∈labelsAt k := ProgressionFreeStars.mem_labels.mpr (Or.inr (Or.inl h))
    exact (cover a ((supp a).mpr mem) odd).resolve_left (by omega)
  have lo := optimal (sorted_column 1 k) A (by
    intro a ha; obtain ⟨m,p⟩ := (in_column ..).mp ha; exact (leaf a m).1 p)
  have hi := optimal (sorted_column 3 k) B (by
    intro a ha; obtain ⟨m,p⟩ := (in_column ..).mp ha; exact (leaf a m).2 p)
  unfold charge
  unfold total at cost
  omega

end
end HiddenDegree.LeafColumns
