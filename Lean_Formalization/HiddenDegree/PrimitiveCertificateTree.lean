import HiddenDegree.PolynomialConsequences
import HiddenDegree.HiddenCharge
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace HiddenDegree.PrimitiveCertificateTree
open Walk FigureTwo CollapseFamily PolynomialFibers PolynomialBounds PolynomialConsequences
open CollapseComparison WalkRealization

def chain : List Nat → List (Nat×Nat)
  | x::y::ys => (x,y)::chain (y::ys)
  | _ => []

def lane (r residue scale : Nat) (rooted : Bool) :=
  let xs := ((List.range r).filter (fun x => x%4=residue)).map (scale*·)
  match xs with
  | [] => []
  | a::_ => (if rooted then [(0,a)] else [])++chain xs

def edges (q : Nat) : Finset (Nat×Nat) :=
  let r := 2*q
  ([(0,5),(0,4),(4,12),(8*(r-1),8*r)] ++ lane r 1 8 true ++ lane r 3 8 true ++
    lane (2*r) 1 4 false ++ lane (2*r) 3 4 false).toFinset

def nodes (q) := (edges q).image Prod.fst ∪ (edges q).image Prod.snd

def graph (q) : SimpleGraph (nodes q) where
  Adj a b := a≠b ∧ ((a.val,b.val)∈edges q ∨ (b.val,a.val)∈edges q)
  symm a b h := ⟨Ne.symm h.1,h.2.symm⟩
  loopless _ h := h.1 rfl

instance (q) : DecidableRel (graph q).Adj := fun a b => inferInstanceAs
  (Decidable (a≠b ∧ ((a.val,b.val)∈edges q ∨ (b.val,a.val)∈edges q)))

def cost (q : Nat) := ∑ e∈edges q,(e.2-e.1)
def emitted (q : Nat) := (nodes q).image (2*·) ∪ (edges q).image (fun e => e.1+e.2)

def Checks (q : Nat) : Prop :=
  0∈nodes q ∧ (∀ y∈nodes q,y≠0 → ∃ x∈nodes q,x<y ∧ (x,y)∈edges q) ∧
  Fintype.card (graph q).edgeSet+1=(nodes q).card ∧
  emitted q=(enlarged q).toFinset ∧ cost q≤40*(2*q)+64
instance (q) : Decidable (Checks q) := by unfold Checks; infer_instance

private theorem connected {q} (ok : Checks q) : (graph q).Connected := by
  let root : nodes q := ⟨0,ok.1⟩
  apply (graph q).connected_iff_exists_forall_reachable.mpr
  refine ⟨root,?_⟩
  have connect (y : Nat) (hy : y∈nodes q) : (graph q).Reachable root ⟨y,hy⟩ := by
    induction y using Nat.strong_induction_on with
    | h y ih =>
      by_cases z : y=0
      · subst y; exact .refl root
      · obtain ⟨x,hx,lt,edge⟩ := ok.2.1 y hy z
        exact (ih x lt hx).trans (show (graph q).Adj ⟨x,hx⟩ ⟨y,hy⟩ from
          ⟨fun eq => lt.ne (congrArg Subtype.val eq),Or.inl edge⟩).reachable
  exact fun v => connect v.val v.property

theorem tree_of_check {q} (ok : Checks q) : (graph q).IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected ok,by simpa only
    [Nat.card_eq_fintype_card,Fintype.card_coe] using ok.2.2.1⟩

def route (q : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,x => ((List.range (16*q+1)).filter (fun y => (x,y)∈edges q)).flatMap
      (fun y => y::route q k y++[x])

def tour (q) := route q (16*q+1) 0

def TourChecks (q : Nat) : Prop := endpoint 0 (tour q)=0 ∧
    (emissions 0 0 (tour q)).toFinset=(enlarged q).toFinset ∧ Walk.length 0 (tour q)=2*cost q
instance (q) : Decidable (TourChecks q) := by unfold TourChecks; infer_instance

theorem representation {q} (ok : TourChecks q) : OddWalkRealizable (enlarged q) := by
  refine ⟨tour q,ok.1,fun a => List.mem_toFinset.symm.trans ?_⟩
  rw [ok.2.1]; exact List.mem_toFinset

theorem inserted_degree {q} (ok : TourChecks q) :
    minimumDegree _ (odd_spectrum_realizable (representation ok))≤1+2*cost q := by
  rw [odd_minimum_degree (representation ok)]
  have same (a) : a∈emissions 0 0 (tour q) ↔ a∈enlarged q := by
    rw [←List.mem_toFinset,ok.2.1,List.mem_toFinset]
  exact Nat.sInf_le (s := walkCosts _) ⟨tour q,ok.1,by rw [ok.2.2],same⟩

/-- Entering at six adds eleven to the cost of any optimal inserted
walk. This includes the boundary parameter q=1 in the supplement. -/
theorem entry_comparison {q} (h : OddWalkRealizable (enlarged q)) :
    ∃ he : Realizable (entrySpectrum q),
      minimumDegree _ he ≤ minimumDegree _ (odd_spectrum_realizable h)+11 := by
  obtain ⟨xs,closed,price,support⟩ := minimum_attained h
  have supp (a) : a∈emissions 1 0 xs ↔ a=5 ∨ a∈(original q).map (1+·) := by
    rw [emissions_shift]
    simp only [List.mem_map,support,enlarged,List.mem_cons]
    constructor
    · rintro ⟨b,rfl|hb,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_,hb,rfl⟩
    · rintro (rfl|⟨x,hx,rfl⟩)
      · exact ⟨4,Or.inl rfl,rfl⟩
      · exact ⟨x,Or.inr hx,rfl⟩
  let ys := 6::liftWalk xs
  have H := (lift_admissible xs).mpr closed
  have adm : EvenAdmissible ys := ⟨H.1,fun y hy =>
    (List.mem_cons.mp hy).elim (fun e => by omega) (H.2 y)⟩
  have cost : 1+Walk.length 0 ys=minimum (enlarged q) h+11 := by
    change 1+(distance 0 6+(distance 6 1+Walk.length (0+1) (xs.map Nat.succ)))=_
    rw [length_succ]; simp only [distance] at *; omega
  have labels (n) : n∈emissions 0 0 ys ↔ n∈entrySpectrum q := by
    change n∈0::6::12::7::emissions 0 (0+1) (xs.map Nat.succ) ↔ _
    rw [emissions_succ]
    have five : 5∈original q := by simp [original]
    have ten : 10∈original q := by simp [original]
    simp only [List.mem_cons,List.mem_map,supp,entrySpectrum,Finset.mem_insert,List.mem_toFinset]
    grind
  obtain ⟨p,deg,sp⟩ := walk_to_polynomial true ys adm
  have eq : spectrum p=entrySpectrum q := sp.trans (Finset.ext (fun n => List.mem_toFinset.trans (labels n)))
  let he : Realizable _ := ⟨p,eq⟩
  refine ⟨he,?_⟩
  rw [odd_minimum_degree h]
  exact (minimumDegree_le he p eq).trans_eq (deg.trans cost)

end HiddenDegree.PrimitiveCertificateTree
