import HiddenDegree.CutMultiplicity
import HiddenDegree.PolynomialConsequences

/-! Small certificates for the individual maximizing masks in the cut table. -/
namespace HiddenDegree.CutWitnessCertificate
open Walk PolynomialBounds PolynomialFibers PolynomialConsequences

def labels (r mask : Nat) := (List.range (2*r+1)).filter mask.testBit
def value (w : List Nat) (a : Nat) := w[a]?.getD 0

def grow (A : List Nat) : List Nat → List Nat → Bool
  | _, [] => true
  | seen,x::rest =>
    A.contains (2*x) && seen.any (fun y => decide (y≠x) && A.contains (y+x)) &&
      grow A (x::seen) rest

private theorem reached {A seen xs} (start : ∀ x∈seen, Reaches A 0 x) (ok : grow A seen xs=true) :
    ∀ x∈xs, Reaches A 0 x := by
  induction xs generalizing seen with
  | nil => simp
  | cons x rest ih =>
    simp only [grow,Bool.and_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨fx,y,hy,ne,edge⟩,tail⟩ := ok
    have rx := Reaches.step (start y hy) fx ne edge
    have next : ∀ z∈x::seen,Reaches A 0 z := fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ rx) (start z)
    exact fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ rx) (ih next tail z)

def checks (A xs w : List Nat) :=
  A.contains 0 && grow A [0] xs && closed A (0::xs) &&
    A.all fun a =>
      let reps := representatives (0::xs) a
      reps.any (fun p => p.2-p.1 == value w a) &&
      reps.all (fun p => decide (value w a ≤ p.2-p.1))

theorem verified {A xs w} (h : checks A xs w=true) :
    OddWalkRealizable A ∧ (∀ x,Reaches A 0 x ↔ x∈0::xs) ∧
    ∀ a∈A,witnessCost A a=value w a := by
  obtain ⟨⟨⟨zero,g⟩,cl⟩,data⟩ := (by simpa only [checks,Bool.and_eq_true,List.contains_iff_mem] using h :
    ((0∈A ∧ grow A [0] xs=true) ∧ closed A (0::xs)=true) ∧ _)
  have rz : Reaches A 0 0 := .refl (by simpa using zero)
  have reach (x) : Reaches A 0 x ↔ x∈0::xs := by
    refine ⟨reachable_in_closed cl (by simp),?_⟩
    intro hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact rz
    · exact reached (fun z hz => (List.mem_singleton.mp hz) ▸ rz) g x hx
  have facts (a) (ha : a∈A) :
      ((representatives (0::xs) a).any fun p => p.2-p.1 == value w a)=true ∧
      ((representatives (0::xs) a).all fun p => decide (value w a≤p.2-p.1))=true := by
    simpa only [Bool.and_eq_true] using List.all_eq_true.mp data a ha
  have shortest (a) (ha : a∈A) : ∃ x y, Reaches A 0 x ∧ Reaches A 0 y ∧
      x+y=a ∧ distance x y=value w a := by
    obtain ⟨⟨x,y⟩,mem,cost⟩ := List.any_eq_true.mp (facts a ha).1
    obtain ⟨hx,hy,le,sum⟩ := mem_representatives.mp mem
    have eq := beq_iff_eq.mp cost
    exact ⟨x,y,(reach x).mpr hx,(reach y).mpr hy,sum,by unfold distance; dsimp at eq; omega⟩
  have real : OddWalkRealizable A := (root_component_criterion A).mpr ⟨zero, fun a ha => by
    obtain ⟨x,y,hx,hy,sum,_⟩ := shortest a ha
    exact ⟨x,y,hx,hy,sum⟩⟩
  refine ⟨real,reach,fun a ha => le_antisymm (Nat.sInf_le (s := witnessLengths A a) (shortest a ha)) ?_⟩
  obtain ⟨x,y,hx,hy,sum,dist⟩ := witnessCost_attained real ha
  have lower (x y) (rx : Reaches A 0 x) (ry : Reaches A 0 y) (le : x≤y) (eq : x+y=a) :
      value w a≤y-x := by
    have hmem := mem_representatives.mpr ⟨(reach x).mp rx,(reach y).mp ry,le,eq⟩
    exact of_decide_eq_true (List.all_eq_true.mp (facts a ha).2 (x,y) hmem)
  rcases le_total x y with le|le
  · have := lower x y hx hy le sum
    unfold distance at dist
    omega
  · have := lower y x hy hx le ((Nat.add_comm y x).trans sum)
    unfold distance at dist
    omega

def sum (A w : List Nat) := ∑ a∈A.toFinset,value w a
def crossings (A w : List Nat) (j : Nat) :=
  (A.toFinset.filter fun a => (a-value w a)/2≤j ∧ j<(a+value w a)/2).card

theorem sum_eq {A xs w} (h : checks A xs w=true) : independentWitnessCost A=sum A w := by
  rw [independentWitnessCost,bill,Finset.sum_map_toList]
  exact Finset.sum_congr rfl (fun a ha => (verified h).2.2 a (List.mem_toFinset.mp ha))

theorem crossing_eq {A xs w} (h : checks A xs w=true) (j : Nat) :
    crossingMultiplicity A j=crossings A w j := by
  unfold crossingMultiplicity crossings
  congr 1
  ext a
  simp only [Finset.mem_filter,List.mem_toFinset,witnessLeft,witnessRight]
  by_cases ha : a∈A
  · rw [(verified h).2.2 a ha]
  · simp [ha]

def Geometry (r : Nat) (A : List Nat) : Prop :=
  Realizable (actualOddLabels A) ∧ Reaches A 0 r ∧ ∀ x,Reaches A 0 x → x≤r

theorem geometry {A xs w r} (h : checks A xs w=true) (hit : r∈0::xs)
    (bounded : (0::xs).all (fun x => decide (x≤r))=true) : Geometry r A :=
  ⟨odd_spectrum_realizable (verified h).1,((verified h).2.1 r).mpr hit,
    fun x hx => of_decide_eq_true (List.all_eq_true.mp bounded x (((verified h).2.1 x).mp hx))⟩

end HiddenDegree.CutWitnessCertificate
