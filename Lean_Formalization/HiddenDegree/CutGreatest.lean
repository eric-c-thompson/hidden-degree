import HiddenDegree.CutExactRow

namespace HiddenDegree.FiniteCutUpper
open Walk CutWitnessCertificate PolynomialConsequences InaccessibleCharging TentWeights
noncomputable section

def totalValues (r : Nat) : Set Nat :=
  {k | ∃ A : List Nat,Geometry r A ∧ independentWitnessCost A=k}

def peakValues (r : Nat) : Set Nat :=
  {k | ∃ A : List Nat,Geometry r A ∧ ∃ j<r,crossingMultiplicity A j=k}

private theorem realizes {A r} (g : Geometry r A) : OddWalkRealizable A :=
  (root_component_criterion A).mpr ((root_component_realizability A).mp g.1)

/-- The upper and lower parts of each row concern the same class of
polynomial spectra, independently of list order and repeated labels. -/
theorem bounds_list {r t p : Nat} (row : ExactRow r t p) {A : List Nat} (g : Geometry r A) :
    independentWitnessCost A≤t ∧ ∀ j<r,crossingMultiplicity A j≤p := by
  have mem (a : Nat) : a∈A.toFinset.toList ↔ a∈A := by simp
  have reach (x) : Reaches A.toFinset.toList 0 x ↔ Reaches A 0 x :=
    ⟨Reaches.mono (fun a => (mem a).mp),Reaches.mono (fun a => (mem a).mpr)⟩
  have real : OddWalkRealizable A.toFinset.toList := by
    obtain ⟨ks,adm,hs⟩ := realizes g
    exact ⟨ks,adm,fun n => (hs n).trans (mem n).symm⟩
  have cost : witnessCost A.toFinset.toList=witnessCost A := by
    funext s
    unfold witnessCost witnessLengths
    simp only [reach]
  have result := row.1 A.toFinset real ((reach _).mpr g.2.1) (fun x hx => g.2.2 x ((reach x).mp hx))
  simpa only [independentWitnessCost,crossingMultiplicity,witnessLeft,witnessRight,
    Finset.toList_toFinset,cost] using result

theorem greatest {r t p : Nat} (row : ExactRow r t p) :
    IsGreatest (totalValues r) t ∧ IsGreatest (peakValues r) p := by
  refine ⟨⟨row.2.1,?_⟩,⟨row.2.2,?_⟩⟩
  · rintro k ⟨A,g,rfl⟩
    exact (bounds_list row g).1
  · rintro k ⟨A,g,j,hj,rfl⟩
    exact (bounds_list row g).2 j hj

/-- Both tests from the supplementary small-mask enumeration and the
equality of the label and cut totals, at an arbitrary height cap. -/
theorem charging_and_sum {r : Nat} {A : List Nat} (g : Geometry r A) :
    ((∃ s∈A,s%2=1) → (∑ m∈holes A,tent r (2*m))≤2*(∑ s∈absentOdd A r,tent r s)) ∧
    r*(holes A).card≤∑ s∈absent A r,tent r s ∧
    (∑ j∈Finset.range r,crossingMultiplicity A j)=independentWitnessCost A := by
  have h := realizes g
  have cap (a) (ha : a∈A) : a≤2*r := by
    obtain ⟨x,y,hx,hy,eq⟩ := ((root_component_criterion _).mp h).2 _ ha
    have := g.2.2 x hx; have := g.2.2 y hy; omega
  exact ⟨odd_absent h g.2.1.formal cap,total_absent h g.2.1.formal cap,
    (independentWitnessCost_eq_sum_crossings A h r cap).symm⟩

end
end HiddenDegree.FiniteCutUpper
