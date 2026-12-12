import HiddenDegree.LeafExcursions

namespace HiddenDegree.LeafColumns
open Walk Pairing ProgressionFreeStars PolynomialFibers PolynomialBounds PolynomialConsequences
noncomputable section

private def tour (G : List Pairing.Group) := G.flatMap (fun p => [p.1,p.2,0])

private theorem returns (G : List Pairing.Group) : endpoint 0 (tour G)=0 := by
  induction G with
  | nil => rfl
  | cons p ps ih => exact ih

private theorem travel (G : List Pairing.Group) : length 0 (tour G)=2*(charges G).sum := by
  induction G with
  | nil => simp [tour,length,charges]
  | cons p ps ih =>
    change length 0 (p.1::p.2::0::tour ps)=2*(max p.1 p.2::charges ps).sum
    simp only [length,distance,List.sum_cons,ih]
    omega

private theorem visit (G : List Pairing.Group) {a : Nat} (hit : a∈members G) :
    a∈emissions 0 0 (tour G) ∧ 2*a∈emissions 0 0 (tour G) := by
  induction G with
  | nil => simp [members] at hit
  | cons p ps ih =>
    change a∈p.1::p.2::members ps at hit
    change a∈emissions 0 0 (p.1::p.2::0::tour ps) ∧ 2*a∈emissions 0 0 (p.1::p.2::0::tour ps)
    rcases List.mem_cons.mp hit with rfl|h
    · simp [emissions]
    rcases List.mem_cons.mp h with rfl|h
    · simp [emissions]
    · obtain ⟨lo,hi⟩ := ih h
      simp [emissions,lo,hi]

private theorem valid_clique {p k : Nat} (G : List Pairing.Group)
    (incl : ∀ a∈members G,a∈column p k) : Valid (labelsAt k) 0 (tour G) := by
  induction G with
  | nil =>
    intro n hn
    simp [tour,emissions] at hn
    exact (label_iff ..).mpr (Or.inl hn)
  | cons g gs ih =>
    change ∀ a∈g.1::g.2::members gs,a∈column p k at incl
    obtain ⟨x,px⟩ := (in_column ..).mp (incl g.1 (by simp))
    obtain ⟨y,py⟩ := (in_column ..).mp (incl g.2 (by simp))
    have edge := (leaf_clique x y).mpr (px.trans py.symm)
    have tail := ih (fun a ha => incl a (by simp [ha]))
    intro n hn
    change n∈emissions 0 0 (g.1::g.2::0::tour gs) at hn
    simp only [emissions,List.mem_cons,Nat.zero_add,Nat.add_zero,Nat.mul_zero] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|hn
    · exact (label_iff ..).mpr (Or.inl rfl)
    · exact mem_labels.mpr (Or.inr (Or.inl x))
    · exact (vertex_iff ..).mpr (Or.inr x)
    · exact edge
    · exact (vertex_iff ..).mpr (Or.inr y)
    · exact mem_labels.mpr (Or.inr (Or.inl y))
    · exact tail _ hn

private def plan (k : Nat) := greedy (column 1 k) ++ greedy (column 3 k)

private theorem support (k : Nat) (n : Nat) :
    n∈emissions 0 0 (tour (plan k)) ↔ n∈labelsAt k := by
  have all (p) := valid_clique (p := p) (k := k) (greedy (column p k))
    (fun a h => (covers ..).mp h)
  have hit (a) (h : a∈leaves k) : a∈members (plan k) := by
    have odd := ((leaf_iff ..).mp h).1
    have eq : members (plan k)=members (greedy (column 1 k))++members (greedy (column 3 k)) := by
      simp only [members,plan,List.flatMap_append]
    rw [eq,List.mem_append,covers,covers,in_column,in_column]
    exact (show a%4=1 ∨ a%4=3 by omega).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)
  constructor
  · have eq : tour (plan k)=tour (greedy (column 1 k))++tour (greedy (column 3 k)) := by
      simp only [tour,plan,List.flatMap_append]
    rw [eq]
    exact valid_append (all 1) (by rw [returns]; exact all 3) n
  · intro h
    rcases mem_labels.mp h with rfl|m|⟨a,m,rfl⟩
    · simpa using vertex_emission 0 0 (tour (plan k))
    · exact (visit _ (hit n m)).1
    · exact (visit _ (hit a m)).2

def spectrumAt (k : Nat) := actualOddLabels (labelsAt k)

theorem feasible (k : Nat) : Realizable (spectrumAt k) := odd_spectrum_realizable (realizable (leaves k))

def F (k : Nat) := minimumDegree (spectrumAt k) (feasible k)

theorem degree_eq_candidate (k : Nat) : F k=candidate k := by
  have hr : OddWalkRealizable (labelsAt k) := realizable (leaves k)
  change minimumDegree (actualOddLabels (labelsAt k)) (odd_spectrum_realizable hr)=_
  rw [odd_minimum_degree hr]
  apply le_antisymm
  · have attain : 1+length 0 (tour (plan k))∈CollapseComparison.walkCosts (labelsAt k) :=
      ⟨_,returns _,rfl,support k⟩
    have cost : (charges (plan k)).sum=charge k := by
      have eq : charges (plan k)=charges (greedy (column 1 k))++charges (greedy (column 3 k)) := by
        simp only [charges,plan,List.map_append]
      rw [eq,List.sum_append,sorted_charges (sorted_column ..),sorted_charges (sorted_column ..)]
      rfl
    rw [travel,cost] at attain
    exact Nat.sInf_le attain
  · obtain ⟨xs,adm,len,supp⟩ := CollapseComparison.minimum_attained hr
    have lower := length_lower xs adm supp
    unfold candidate
    omega

theorem recurrence (k : Nat) : F (k+4)=F k+8*k+24 := by rw [degree_eq_candidate,degree_eq_candidate,four_more]

theorem base_degrees : F 0=1 ∧ F 1=3 ∧ F 2=9 ∧ F 3=17 := by
  simpa only [degree_eq_candidate] using initial_values

theorem formula (k : Nat) :
    F k=(k+1)^2+(if k%4=3 then 1 else 0)-(if k%4=1 then 1 else 0) :=
  (degree_eq_candidate k).trans (closed_form k)

end
end HiddenDegree.LeafColumns
