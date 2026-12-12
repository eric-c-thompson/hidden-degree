import HiddenDegree.CutChoiceColumns

namespace HiddenDegree.CutChoiceBounds
open Walk MidpointGraphs InaccessibleCharging ShortestCutPairs
open CutParallelGates CutParallelTally CutParallelWords Enumeration
open private mixed_absent from HiddenDegree.InaccessibleCharging
open private reject_bit from HiddenDegree.CutParallelGates

/-- Each bit selects a set of allowed shortest pairs. The only required
direction is that every compulsory positive-length pair is retained. -/
def Covers (A : List Nat) (edge : Nat → Nat → Nat) (i : Nat) : Prop :=
  ∀ s∈A,witnessLeft A s<witnessRight A s →
    (edge (witnessLeft A s) (witnessRight A s)).testBit i=true

def mixedAt (v u : Nat → Nat) (s a : Nat) :=
  if a≤s then v a &&& u (s-a) else 0

def refined (mask r : Nat) (v u allow : Nat → Nat) (x y : Nat) :=
  if x<y then
    gate mask r v x y &&& (if (x+y)%2=1 then mask else allow ((x+y)/2)) &&&
    reject mask (List.range (r+1)) (mixedAt v u (x+y))
  else 0

theorem retains {A : List Nat} (real : OddWalkRealizable A) {r i mask : Nat}
    (cap : ∀ x,Reaches A 0 x → x≤r) {v u allow : Nat → Nat}
    (on : mask.testBit i=true) (nodes : ∀ x,(v x).testBit i=true ↔ x∈vertices A)
    (chosen : ∀ x,(u x).testBit i=true → x∈holes A)
    (includes : ∀ x∈holes A,(allow x).testBit i=true) :
    Covers A (refined mask r v u allow) i := by
  intro s hs pos
  let x := witnessLeft A s
  let y := witnessRight A s
  have pair : PossibleEdge (vertices A) x y := compulsory real hs pos
  have sum : x+y=s := (shortest_witness_endpoints real hs).2.2.2.1
  have lt : x<y := pos
  have main := (gate_iff on nodes (fun z hz => cap z (mem_vertices.mp hz)) x y).mpr pair
  change (refined mask r v u allow x y).testBit i=true
  simp only [refined,if_pos lt,Nat.testBit_and,Bool.and_eq_true,main,true_and,reject_bit on]
  constructor
  · split
    · exact on
    · rename_i even
      have eq : 2*((x+y)/2)=s := by omega
      have missing : (x+y)/2∉vertices A := by
        intro hm
        apply pair.2.2.2.1 _ hm (by omega) (by omega)
        rwa [show x+y-(x+y)/2=(x+y)/2 by omega]
      apply includes
      simp only [holes,Finset.mem_sdiff,List.mem_toFinset,mem_formalVertices,eq]
      exact ⟨hs,missing⟩
  · intro a _
    unfold mixedAt
    split
    · rename_i le
      apply Bool.eq_false_iff.mpr
      intro bit
      rw [Nat.testBit_and,Bool.and_eq_true] at bit
      obtain ⟨ha,hu⟩ := bit
      have absent := mixed_absent (chosen _ hu) (mem_vertices.mp ((nodes a).mp ha))
      exact absent (by rwa [show x+y-a+a=s by omega])
    · simp

private def crossings (r i : Nat) (edge : Nat → Nat → Nat) (j : Nat) :=
  (((Finset.range (r+1)).product (Finset.range (r+1))).filter fun w =>
    w.1≤j ∧ j<w.2 ∧ (edge w.1 w.2).testBit i=true).card

private theorem measured (r i : Nat) (edge : Nat → Nat → Nat) (j : Nat) :
    CutParallelWords.read i (atCut r edge j)=crossings r i edge j := by
  unfold crossings
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  erw [Finset.sum_product]
  rw [atCut,read_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases lo : x≤j
  · simp only [if_pos lo,read_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hi : j<y <;> cases b : (edge x y).testBit i <;>
      simp [hi,lo,CutParallelWords.read,digit,b]
  · simp [lo,CutParallelWords.read]

theorem bound {A : List Nat} (real : OddWalkRealizable A) {r i : Nat}
    (cap : ∀ x,Reaches A 0 x → x≤r) {edge} (kept : Covers A edge i) (j : Nat) :
    crossingMultiplicity A j ≤ CutParallelWords.read i (atCut r edge j) := by
  rw [measured]
  unfold crossingMultiplicity crossings
  apply Finset.card_le_card_of_injOn (fun s => (witnessLeft A s,witnessRight A s))
  · intro s hs
    obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp hs
    have ha := List.mem_toFinset.mp mem
    obtain ⟨rx,ry,_⟩ := shortest_witness_endpoints real ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (cap _ rx)),Finset.mem_range.mpr (Nat.lt_succ_of_le (cap _ ry))⟩,
      lo,hi,kept s ha (lt_of_le_of_lt lo hi)⟩
  · intro s hs t ht eq
    have a := (shortest_witness_endpoints real (List.mem_toFinset.mp (Finset.mem_filter.mp hs).1)).2.2.2.1
    have b := (shortest_witness_endpoints real (List.mem_toFinset.mp (Finset.mem_filter.mp ht).1)).2.2.2.1
    exact a.symm.trans ((congrArg (fun p : Nat×Nat => p.1+p.2) eq).trans b)

def excess (r mask t p : Nat) (edge : Nat → Nat → Nat) :=
  let crosses := atCut r edge
  above mask (sum crosses r) t |||
    Packed.merge (fun j => above mask (crosses j) p) (List.range r)

theorem bound_both {A : List Nat} (real : OddWalkRealizable A) {r i mask t p : Nat}
    (cap : ∀ x,Reaches A 0 x → x≤r) (on : mask.testBit i=true)
    {edge} (kept : Covers A edge i) (ok : excess r mask t p edge=0) :
    independentWitnessCost A≤t ∧ ∀ j<r,crossingMultiplicity A j≤p := by
  have no : ¬(excess r mask t p edge).testBit i=true := by simp [ok]
  simp only [excess,Nat.testBit_or,Bool.or_eq_true,Packed.merge_bit,List.mem_range,
    read_above i _ on,read_sum] at no
  have below (a) (ha : a∈A) : a≤2*r := by
    obtain ⟨x,y,rx,ry,eq⟩ := ((root_component_criterion _).mp real).2 a ha
    have := cap x rx; have := cap y ry; omega
  rw [independentWitnessCost_eq_sum_crossings A real r below]
  exact ⟨(Finset.sum_le_sum (fun j _ => bound real cap kept j)).trans
    (Nat.le_of_not_gt (fun gt => no (Or.inl gt))),fun j hj => (bound real cap kept j).trans
    (Nat.le_of_not_gt (fun gt => no (Or.inr ⟨j,hj,gt⟩)))⟩

end HiddenDegree.CutChoiceBounds
