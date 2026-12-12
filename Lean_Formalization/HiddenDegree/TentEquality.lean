import HiddenDegree.TwoPoleDegree
import HiddenDegree.TentWeights

namespace HiddenDegree.TentEquality
open Walk TentWeights FigureTwo
open scoped Classical
noncomputable section

def oddSums (r : Nat) := (Finset.range r).image (fun i => 2*i+1)
def received (A : List Nat) (s : Nat) := if s∈A then witnessCost A s else 0
def saving (A : List Nat) (r s : Nat) := tent r s - received A s

theorem mem_oddSums {s r : Nat} : s∈oddSums r ↔ s%2=1 ∧ s≤2*r := by
  constructor
  · intro hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    have := Finset.mem_range.mp hi
    omega
  · rintro ⟨o,b⟩
    exact Finset.mem_image.mpr ⟨s/2,Finset.mem_range.mpr (by omega),by omega⟩

theorem total_received {A : List Nat} {r : Nat} (cap : ∀ s∈A,s≤2*r) (h : AllReachable A) :
    independentWitnessCost A = ∑ s∈oddSums r,received A s := by
  let P := A.toFinset ∩ oddSums r
  have cut := Finset.sum_subset (f := witnessCost A) (Finset.inter_subset_left : P⊆A.toFinset) (by
    intro s hs out
    have hm := List.mem_toFinset.mp hs
    have p : s%2≠1 := fun e => out (Finset.mem_inter.mpr ⟨hs,mem_oddSums.mpr ⟨e,cap _ hm⟩⟩)
    exact even_cost_zero h hm (by omega))
  have collect := Finset.sum_subset (f := received A) (Finset.inter_subset_right : P⊆oddSums r) (by
    intro s ho out
    have hm : s∉A := fun e => out (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr e,ho⟩)
    simp [received,hm])
  rw [independentWitnessCost,Walk.bill,Finset.sum_map_toList,← cut,← collect]
  exact Finset.sum_congr rfl (fun s hs => by simp [received,List.mem_toFinset.mp (Finset.mem_inter.mp hs).1])

theorem loss_budget {A : List Nat} {r : Nat} (h : OddWalkRealizable A) (full : AllReachable A)
    (cap : ∀ s∈A,s≤2*r) :
    independentWitnessCost A + (∑ s∈oddSums r,saving A r s) = (r*r+1)/2 := by
  rw [total_received cap full,← Finset.sum_add_distrib,← odd_tent_sum]
  have point (s) : received A s + saving A r s=tent r s := by
    unfold received saving
    by_cases m : s∈A
    · simp only [received,if_pos m]
      have := cost_le_tent h cap m
      omega
    · simp [received,m]
  simp_rw [point]
  exact Finset.sum_image (fun a _ b _ eq => by change 2*a+1=2*b+1 at eq; omega)

theorem equality {A : List Nat} {q : Nat} (pos : 0<q) (h : OddWalkRealizable A)
    (full : AllReachable A) (top : 4*q∈A) (cap : ∀ s∈A,s≤4*q) :
    independentWitnessCost A=2*q*q ↔ ∀ s,s∈A ↔ s∈twoPoleLabels q := by
  let r := 2*q
  have bound (s) (hs : s∈A) : s≤2*r := by have := cap _ hs; dsimp [r]; omega
  have lossEq := loss_budget h full bound
  have square : (r*r+1)/2=2*q*q := by
    have e : r*r=2*(2*q*q) := by dsimp [r]; ring
    omega
  rw [square] at lossEq
  have z := ((root_component_criterion _).mp h).1
  constructor
  · intro eq
    have nothing : ∑ s∈oddSums r,saving A r s=0 := by omega
    have saturate (s) (hs : s∈oddSums r) : s∈A ∧ witnessCost A s=tent r s := by
      have zero := (Finset.sum_eq_zero_iff.mp nothing) s hs
      have odd := mem_oddSums.mp hs
      have tpos : 0<tent r s := by unfold tent; omega
      by_cases allowed : s∈A
      · have upper := cost_le_tent h bound allowed
        simp [saving,received,allowed] at zero
        exact ⟨allowed,by omega⟩
      · simp [saving,received,allowed] at zero
        omega
    have touches {x y : Nat} (hx : Reaches A 0 x) (hy : Reaches A 0 y) (odd : (x+y)%2=1) :
        x=0 ∨ y=0 ∨ x=r ∨ y=r := by
      have bx := bound _ hx.formal
      have by' := bound _ hy.formal
      have e := (saturate (x+y) (mem_oddSums.mpr ⟨odd,by omega⟩)).2
      have cost := witnessCost_le hx hy
      rw [e] at cost
      unfold tent distance at cost
      omega
    have oddVertex (x) (odd : x%2=1) (lt : x<r) : Reaches A 0 x := by
      have allowed := (saturate x (mem_oddSums.mpr ⟨odd,by omega⟩)).1
      obtain ⟨a,b,ha,hb,ab⟩ := ((root_component_criterion _).mp h).2 x allowed
      have endpt := touches ha hb (by omega)
      rcases (show a=x ∨ b=x by omega) with e | e
      · exact e ▸ ha
      · exact e ▸ hb
    have one := oddVertex 1 (by decide) (by dsimp [r]; omega)
    have classify (x) (hx : 2*x∈A) : x=0 ∨ x=r ∨ x%2=1 := by
      by_contra! bad
      have e := touches (full x hx) one (by omega)
      dsimp [r] at *
      omega
    intro s
    rw [CollapseFamily.mem_twoPoleLabels]
    constructor
    · intro hs
      have b := cap _ hs
      by_cases odd : s%2=1
      · omega
      · have e : 2*(s/2)=s := by omega
        have := classify _ (e ▸ hs)
        dsimp [r] at this
        omega
    · rintro (rfl | rfl | hm | odd)
      · exact z
      · exact top
      · have := (oddVertex (s/2) (by omega) (by dsimp [r]; omega)).formal
        rwa [show 2*(s/2)=s by omega] at this
      · exact (saturate _ (mem_oddSums.mpr ⟨odd.1,by dsimp [r]; omega⟩)).1
  · intro spec
    have nothing : (∑ s∈oddSums r,saving A r s)=0 := by
      apply Finset.sum_eq_zero
      intro s hs
      obtain ⟨odd,b⟩ := mem_oddSums.mp hs
      have allowed := (spec s).mpr ((CollapseFamily.mem_twoPoleLabels ..).mpr (by dsimp [r] at b; omega))
      obtain ⟨x,y,hx,hy,sum,cost⟩ := witnessCost_attained h allowed
      have xv := (TwoPoleDegree.formal_heights ..).mp ((spec _).mp hx.formal)
      have yv := (TwoPoleDegree.formal_heights ..).mp ((spec _).mp hy.formal)
      simp only [saving,received,if_pos allowed]
      unfold tent distance at *
      dsimp [r] at *
      omega
    omega

end
end HiddenDegree.TentEquality
