import HiddenDegree.CutParallelTally
import HiddenDegree.SpectrumCounts

namespace HiddenDegree.CutParallelCoverage
open CutParallelGates CutParallelTally ShortestCutPairs Walk MidpointGraphs
open FiniteEnvelope Enumeration.Projected

/-- Encode the interior heights of a chosen interval. Truncation explicitly
bounds the integer address even for the empty interval. -/
noncomputable def address (W : Finset Nat) (base n : Nat) :=
  supportMask ((Finset.range n).filter fun k => base+k∈W) % 2^n

theorem address_bit (W : Finset Nat) (base n k : Nat) :
    (address W base n).testBit k=true ↔ k<n ∧ base+k∈W := by
  simp [address,Nat.testBit_mod_two_pow,support_bit]

theorem cover {r d : Nat} {W : Finset Nat} (root : 0∈W) (top : r∈W) (cap : ∀ x∈W,x≤r) :
    ∃ h<2^(r-1-d),∃ i<2^d, V r ((h <<< d) ||| i)=W := by
  refine ⟨address W (1+d) (r-1-d),Nat.mod_lt _ (by positivity),
    address W 1 d,Nat.mod_lt _ (by positivity),?_⟩
  ext x
  simp only [V,Finset.mem_insert,Finset.mem_filter,Finset.mem_range,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,address_bit]
  by_cases z : x=0
  · subst x; simp [root]
  by_cases t : x=r
  · subst x; simp [top]
  have pos : 0<x := Nat.pos_of_ne_zero z
  by_cases inner : x<r
  · by_cases short : x-1<d
    · have eq : 1+(x-1)=x := by omega
      simp [z,t,inner,short,show ¬x-1≥d by omega,eq]
    · have eq : 1+d+(x-1-d)=x := by omega
      simp [z,t,inner,short,show x-1≥d by omega,show x-1-d<r-1-d by omega,eq]
  · have out : x∉W := fun hx => (by have := cap x hx; omega)
    simp [z,t,inner,out]

/-- When the coarse bound fails for a bit position, the finite inaccessible-set
certificate discharges exactly that position. No generator output is trusted. -/
theorem universal {r d t p : Nat} {A : Finset Nat}
    (cert : ∀ h<2^(r-1-d),∀ i<2^d,(flagged r d h t p).testBit i=true →
      FiniteCutUpper.fixed r t p (V r ((h <<< d) ||| i))=true)
    (real : OddWalkRealizable A.toList) (hit : Reaches A.toList 0 r)
    (cap : ∀ x,Reaches A.toList 0 x → x≤r) :
    independentWitnessCost A.toList≤t ∧ ∀ j<r,crossingMultiplicity A.toList j≤p := by
  let W := MidpointGraphs.vertices A.toList
  let U := InaccessibleCharging.holes A.toList
  have reach (x) : x∈W ↔ Reaches A.toList 0 x := MidpointGraphs.mem_vertices
  have root : 0∈W := (reach 0).mpr (.refl (by simpa using ((root_component_criterion _).mp real).1))
  have top : r∈W := (reach r).mpr hit
  have bounded (x) (hx : x∈W) := cap x ((reach x).mp hx)
  obtain ⟨h,hh,i,hi,eq⟩ := cover (d := d) root top bounded
  cases check : (flagged r d h t p).testBit i with
  | false =>
    obtain ⟨cost,cuts⟩ := passes hi check
    rw [eq] at cost cuts
    exact ⟨(price_le real cap).trans cost,fun j hj => (crossing_le real cap j).trans (cuts j hj)⟩
  | true =>
    have fixed := cert h hh i hi check
    rw [eq] at fixed
    have hole (x) : x∈U ↔ 2*x∈A.toList ∧ ¬Reaches A.toList 0 x := by
      simp [U,InaccessibleCharging.holes,mem_formalVertices,MidpointGraphs.mem_vertices]
    have form (x) : 2*x∈A ↔ x∈W ∨ x∈U := by
      rw [reach,hole]
      by_cases hx : Reaches A.toList 0 x
      · simp [hx,Finset.mem_toList.mp hx.formal]
      · simp [hx]
    have fit : Fits W U A := ⟨real,fun x => (reach x).symm,form⟩
    have apart : Disjoint W U := Finset.disjoint_left.mpr (fun {x} hx hu => ((hole x).mp hu).2 ((reach x).mp hx))
    apply FiniteCutUpper.fixed_sound fixed root apart fit
    intro u hu
    obtain ⟨x,y,hx,hy,e⟩ := ((root_component_criterion _).mp real).2 _ ((hole u).mp hu).1
    have := cap x hx; have := cap y hy; omega

/-- An untrusted producer lists exceptional addresses. Kernel equality of
the full word prevents omissions. Each listed address has a separate exact
upper bound over all choices of the inaccessible vertices. -/
def exceptional (is : List Nat) := Enumeration.Packed.merge (fun i => 2^i) is

theorem exceptional_iff (is : List Nat) (i : Nat) :
    (exceptional is).testBit i=true ↔ i∈is := by
  simp only [exceptional,Enumeration.Packed.merge_bit,Nat.testBit_two_pow,decide_eq_true_eq]
  exact ⟨fun ⟨j,hj,e⟩ => e ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem chunk {r d h t p : Nat} {is : List Nat}
    (eq : flagged r d h t p=exceptional is)
    (exact_check : ∀ i∈is,FiniteCutUpper.fixed r t p (V r ((h <<< d) ||| i))=true)
    (i : Nat) (_ : i<2^d) (yes : (flagged r d h t p).testBit i=true) :
    FiniteCutUpper.fixed r t p (V r ((h <<< d) ||| i))=true := by
  rw [eq] at yes
  exact exact_check i ((exceptional_iff is i).mp yes)

end HiddenDegree.CutParallelCoverage
