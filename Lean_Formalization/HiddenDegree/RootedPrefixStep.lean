import HiddenDegree.RootedPrefixCensus

namespace HiddenDegree.RootedPrefixCensus

abbrev Item := List Nat × Nat

def checkItem (R n : Nat) (p : Item) :=
  (List.range (R+1)).all fun a =>
    p.2.testBit a == decide (Allowed R (n+1) (entry (p.1++[a])))

def children (R : Nat) (ps : List Item) : List (List Nat) :=
  ps.flatMap fun p => ((List.range (R+1)).filter p.2.testBit).map fun a => p.1++[a]

theorem finite_step {R n : Nat} {ps : List Item} (before : rows R n=(ps.map Prod.fst).toFinset)
    (verified : ps.all (checkItem R n)=true) : rows R (n+1)=(children R ps).toFinset := by
  classical
  have bit (p : Item) (hp : p∈ps) (a : Nat) (ha : a<R+1) :
      p.2.testBit a=true ↔ Allowed R (n+1) (entry (p.1++[a])) := by
    have e := List.all_eq_true.mp (List.all_eq_true.mp verified p hp) a (List.mem_range.mpr ha)
    exact (beq_iff_eq.mp e) ▸ decide_eq_true_iff
  ext xs
  simp only [rows,before,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_image,
    Finset.mem_range,List.mem_toFinset,children,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨⟨_,⟨p,hp,rfl⟩,a,ha,rfl⟩,ok⟩
    exact ⟨p,hp,a,⟨ha,(bit p hp a ha).mpr ok⟩,rfl⟩
  · rintro ⟨p,hp,a,⟨ha,seen⟩,rfl⟩
    exact ⟨⟨p.1,⟨p,hp,rfl⟩,a,ha,rfl⟩,(bit p hp a ha).mp seen⟩

end HiddenDegree.RootedPrefixCensus
