import HiddenDegree.FiniteCutUpper
namespace HiddenDegree.ShortestCutPairs
open Walk MidpointGraphs

/-- With only the reachable set fixed, an even positive-cost label
requires an inaccessible midpoint. Its mixed sums cannot double another
reachable vertex. A shortest pair cannot enclose a closer same-sum pair. -/
def PossibleEdge (V : Finset Nat) (x y : Nat) : Prop :=
  x∈V ∧ y∈V ∧ x<y ∧
  (∀ t∈V,x<t → 2*t≤x+y → x+y-t∉V) ∧
  ((x+y)%2=1 ∨ ∀ a∈V,∀ b∈V,(x+y)/2+a≠2*b)

instance (V : Finset Nat) (x y) : Decidable (PossibleEdge V x y) := by
  unfold PossibleEdge
  infer_instance

theorem compulsory {A : List Nat} (hr : OddWalkRealizable A) {s : Nat} (hs : s∈A)
    (pos : witnessLeft A s < witnessRight A s) :
    PossibleEdge (vertices A) (witnessLeft A s) (witnessRight A s) := by
  let x := witnessLeft A s
  let y := witnessRight A s
  obtain ⟨hx,hy,le,sum,cost⟩ := shortest_witness_endpoints hr hs
  change Reaches A 0 x at hx
  change Reaches A 0 y at hy
  change x+y=s at sum
  change y-x=witnessCost A s at cost
  change x<y at pos
  change PossibleEdge _ x y
  have test {a b : Nat} (ra : Reaches A 0 a) (rb : Reaches A 0 b) (eq : a+b=s) :
      witnessCost A s≤distance a b :=
    Nat.sInf_le (s := witnessLengths A s) ⟨a,b,ra,rb,eq,rfl⟩
  refine ⟨mem_vertices.mpr hx,mem_vertices.mpr hy,pos,?_,?_⟩
  · intro t rt lo below mem
    have smaller := test (mem_vertices.mp rt) (mem_vertices.mp mem) (by omega)
    unfold distance at smaller
    omega
  · by_cases odd : (x+y)%2=1
    · exact Or.inl odd
    · right
      let mid := (x+y)/2
      have formal : 2*mid∈A := by rwa [show 2*mid=s by dsimp [mid]; omega]
      have no : ¬Reaches A 0 mid := by
        intro rm
        have smaller := test rm rm (by dsimp [mid]; omega)
        simp [distance] at smaller
        omega
      intro a ha b hb eq
      have ra := mem_vertices.mp ha
      have rb := mem_vertices.mp hb
      have different : a≠mid := fun e => no (e ▸ ra)
      exact no (.step ra formal different (by
        have val := rb.formal
        change mid+a=2*b at eq
        rwa [Nat.add_comm a mid,eq]))

def pairs (r : Nat) (V : Finset Nat) :=
  ((Finset.range (r+1)).product (Finset.range (r+1))).filter fun w => PossibleEdge V w.1 w.2

def count (r : Nat) (V : Finset Nat) (j) :=
  ((pairs r V).filter (fun w => w.1≤j ∧ j<w.2)).card

theorem crossing_le {A : List Nat} (real : OddWalkRealizable A) {r}
    (cap : ∀ x,Reaches A 0 x → x≤r) (j : Nat) : crossingMultiplicity A j≤count r (vertices A) j := by
  let f := fun s => (witnessLeft A s,witnessRight A s)
  unfold crossingMultiplicity count
  apply Finset.card_le_card_of_injOn f
  · intro s hs
    obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp hs
    have ha := List.mem_toFinset.mp mem
    have ⟨rx,ry,_,_,_⟩ := shortest_witness_endpoints real ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (cap _ rx)),Finset.mem_range.mpr (Nat.lt_succ_of_le (cap _ ry))⟩,
      compulsory real ha (lt_of_le_of_lt lo hi)⟩,lo,hi⟩
  · intro s hs t ht eq
    have a := (shortest_witness_endpoints real (List.mem_toFinset.mp (Finset.mem_filter.mp hs).1)).2.2.2.1
    have b := (shortest_witness_endpoints real (List.mem_toFinset.mp (Finset.mem_filter.mp ht).1)).2.2.2.1
    have h := congrArg (fun p : Nat×Nat => p.1+p.2) eq
    change witnessLeft A s+witnessRight A s=witnessLeft A t+witnessRight A t at h
    omega

theorem price_le {A : List Nat} (real : OddWalkRealizable A) {r}
    (cap : ∀ x,Reaches A 0 x → x≤r) :
    independentWitnessCost A ≤ ∑ j∈Finset.range r,count r (vertices A) j := by
  have bound (a) (ha : a∈A) : a≤2*r := by
    obtain ⟨x,y,rx,ry,eq⟩ := ((root_component_criterion _).mp real).2 a ha
    have := cap x rx; have := cap y ry; omega
  rw [independentWitnessCost_eq_sum_crossings A real r bound]
  exact Finset.sum_le_sum (fun j _ => crossing_le real cap j)

end HiddenDegree.ShortestCutPairs
