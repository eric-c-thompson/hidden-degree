import HiddenDegree.TwoPoleDegree
import HiddenDegree.ForcedCuts

namespace HiddenDegree.TwoPoleDegree
open FigureTwo CollapseFamily Walk
noncomputable section

theorem odd_representation {q a x y : Nat} (odd : a%2=1)
    (rx : Reaches (twoPoleLabels q) 0 x) (ry : Reaches (twoPoleLabels q) 0 y)
    (order : x≤y) (sum : x+y=a) :
    (a<2*q ∧ x=0 ∧ y=a) ∨ (2*q<a ∧ x=a-2*q ∧ y=2*q) := by
  have hx := (formal_heights ..).mp rx.formal
  have hy := (formal_heights ..).mp ry.formal
  omega

theorem optional_leaf_edge {q x y : Nat} (ox : x%2=1) (oy : y%2=1)
    (a : x<2*q) (b : y<2*q) :
    x+y∈twoPoleLabels q ↔ x%4=y%4 := by
  rw [mem_twoPoleLabels]
  omega

theorem optional_pole_edge {q : Nat} (pos : 0<q) :
    0+2*q∈twoPoleLabels q ↔ q%2=1 := by
  rw [mem_twoPoleLabels]
  omega

private def cutLabel (q j i : Nat) := if j<2*i+1 then 2*i+1 else 2*q+(2*i+1)

theorem cut_characterization {q j : Nat} (pos : 0<q) (cut : j<2*q) (a : Nat) :
    (a∈twoPoleLabels q ∧ witnessLeft (twoPoleLabels q) a≤j ∧ j<witnessRight (twoPoleLabels q) a) ↔
    ∃ i<q,cutLabel q j i=a := by
  have ends (mem : a∈twoPoleLabels q) (odd : a%2=1) := by
    obtain ⟨rx,ry,order,s,_⟩ := shortest_witness_endpoints (realizable pos) mem
    exact odd_representation odd rx ry order s
  constructor
  · rintro ⟨mem,left,right⟩
    have odd : a%2=1 := by
      by_contra no
      have eq : 2*(a/2)=a := by omega
      have r := all_reachable pos (a/2) (by rwa [eq])
      have z := witnessCost_double r
      rw [eq] at z
      unfold witnessLeft at left
      unfold witnessRight at right
      omega
    rcases ends mem odd with lo|hi
    · exact ⟨a/2,by omega,by unfold cutLabel; split <;> omega⟩
    · exact ⟨(a-2*q)/2,by omega,by unfold cutLabel; split <;> omega⟩
  · rintro ⟨i,lt,eq⟩
    unfold cutLabel at eq
    have odd : a%2=1 := by split at eq <;> omega
    have mem : a∈twoPoleLabels q := (mem_twoPoleLabels ..).mpr (by split at eq <;> omega)
    have side := ends mem odd
    exact ⟨mem,by split at eq <;> omega,by split at eq <;> omega⟩

/-- Exactly one of the two mandatory spokes of each leaf crosses a given cut. -/
theorem cut_count {q j : Nat} (pos : 0<q) (cut : j<2*q) :
    crossingMultiplicity (twoPoleLabels q) j=q := by
  let f := cutLabel q j
  have inj : Set.InjOn f (Finset.range q : Set Nat) := by
    intro i hi k hk eq
    have bi := Finset.mem_range.mp hi
    have bk := Finset.mem_range.mp hk
    unfold f cutLabel at eq
    split_ifs at eq <;> omega
  have eq : ((twoPoleLabels q).toFinset.filter (fun a =>
      witnessLeft (twoPoleLabels q) a≤j ∧ j<witnessRight (twoPoleLabels q) a)) =
      (Finset.range q).image f := by
    ext a
    simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_image,Finset.mem_range]
    exact cut_characterization pos cut a
  rw [crossingMultiplicity,eq,Finset.card_image_of_injOn inj,Finset.card_range]

theorem compulsory_weight {q : Nat} (pos : 0<q) :
    independentWitnessCost (twoPoleLabels q) = q*(2*q) := by
  rw [independentWitnessCost_eq_sum_crossings _ (realizable pos) (2*q) (by
    intro a ha; have := (mem_twoPoleLabels ..).mp ha; omega)]
  calc
    _ = ∑ _j∈Finset.range (2*q),q := Finset.sum_congr rfl
      (fun _ h => cut_count pos (Finset.mem_range.mp h))
    _ = q*(2*q) := by simp [Nat.mul_comm]

theorem forced_spokes {q : Nat} (pos : 0<q) {ks : List Nat}
    (support : ∀ n,n∈emissions 0 0 ks ↔ n∈twoPoleLabels q) {h : Nat}
    (odd : h%2=1) (lt : h<2*q) :
    ((0,h)∈steps 0 ks ∨ (h,0)∈steps 0 ks) ∧
    ((2*q,h)∈steps 0 ks ∨ (h,2*q)∈steps 0 ks) := by
  have root : Reaches (twoPoleLabels q) 0 0 := .refl ((mem_twoPoleLabels ..).mpr (by omega))
  have reach := walk_vertices_reachable ks root (fun n => (support n).mp)
  have get (a j : Nat) (cut : j<2*q) (eq : cutLabel q j (h/2)=a) :
      ∃ x y,(x,y)∈steps 0 ks ∧ x+y=a ∧
      (x=0 ∨ x=2*q ∨ (x%2=1 ∧ x<2*q)) ∧ (y=0 ∨ y=2*q ∨ (y%2=1 ∧ y<2*q)) := by
    obtain ⟨mem,l,r⟩ := (cut_characterization pos cut a).mpr ⟨h/2,by omega,eq⟩
    obtain ⟨x,y,edge,sum,_⟩ := forced_crossing_step (realizable pos) support mem l r
    obtain ⟨hx,hy,_⟩ := step_data 0 ks edge
    exact ⟨x,y,edge,sum,(formal_heights ..).mp (reach x hx).formal,
      (formal_heights ..).mp (reach y hy).formal⟩
  constructor
  · obtain ⟨x,y,edge,sum,hx,hy⟩ := get h 0 (by omega) (by unfold cutLabel; split <;> omega)
    rcases (show (x=0 ∧ y=h) ∨ (x=h ∧ y=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl edge
    · exact Or.inr edge
  · obtain ⟨x,y,edge,sum,hx,hy⟩ := get (2*q+h) h lt (by unfold cutLabel; split <;> omega)
    rcases (show (x=2*q ∧ y=h) ∨ (x=h ∧ y=2*q) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl edge
    · exact Or.inr edge

end
end HiddenDegree.TwoPoleDegree
