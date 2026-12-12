import HiddenDegree.TwoPoleDegree
import HiddenDegree.ForcedCuts

namespace HiddenDegree.CollapseFamily
open FigureTwo Walk CollapseComparison
noncomputable section

theorem scaled_core (q x : Nat) :
    x∈core q ↔ x=5 ∨ ∃ v,2*v∈twoPoleLabels q ∧ x=8*v := by
  rw [mem_core]
  constructor
  · intro h
    by_cases e : x=5
    · exact Or.inl e
    · exact Or.inr ⟨x/8,(TwoPoleDegree.formal_heights ..).mpr (by omega),by omega⟩
  · rintro (rfl|⟨v,h,rfl⟩)
    · omega
    · have := (TwoPoleDegree.formal_heights ..).mp h; omega

theorem scaled_internal (q x y : Nat) :
    8*x+8*y∈original q ↔ x+y∈twoPoleLabels q := by
  rw [mem_original,mem_twoPoleLabels]
  omega

theorem pendant_neighbor {q x : Nat} (core_x : x∈core q) (ne : x≠5) :
    5+x∈original q ↔ x=0 := by
  rw [mem_core] at core_x
  rw [mem_original]
  omega

theorem pendant_forced {q : Nat} (hq : 0<q) {ks : List Nat}
    (support : ∀ n,n∈emissions 0 0 ks ↔ n∈original q) :
    (0,5)∈steps 0 ks ∨ (5,0)∈steps 0 ks := by
  have mem : 5∈original q := (mem_original ..).mpr (by omega)
  obtain ⟨x,y,ord,sum,_⟩ := shortest_witness_endpoints (original_realizable hq) mem
  have coreVertex (z) (hz : Reaches (original q) 0 z) := (mem_core ..).mp ((original_component hq z).mp hz)
  have L := coreVertex _ x
  have R := coreVertex _ y
  obtain ⟨u,v,e,s,_⟩ := forced_crossing_step (original_realizable hq) support mem
    (j := 0) (by omega) (by omega)
  have root : Reaches (original q) 0 0 := .refl ((mem_original ..).mpr (by omega))
  have reach := walk_vertices_reachable ks root (fun n => (support n).mp)
  obtain ⟨hu,hv,_⟩ := step_data 0 ks e
  have U := coreVertex _ (reach u hu)
  have V := coreVertex _ (reach v hv)
  rcases (show (u=0 ∧ v=5) ∨ (u=5 ∧ v=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl e
  · exact Or.inr e

theorem inaccessible_exact {q : Nat} (hq : 0<q) (x : Nat) :
    (2*x∈original q ∧ ¬Reaches (original q) 0 x) ↔ x∈hiddenRow q := by
  rw [original_component hq,mem_core,mem_hiddenRow,mem_original]
  omega

theorem doubled_hidden_price {q h : Nat} (hq : 0<q) (hh : h∈hiddenRow q) :
    witnessCost (original q) (2*h)=min (2*h) (32*q-2*h) := by
  have ha := mem_formalVertices.mp ((original_heights h q).mpr (Or.inr hh))
  obtain ⟨x,y,ord,sum,cost⟩ := shortest_witness_endpoints (original_realizable hq) ha
  have uniq := private_witness hh ((original_component hq _).mp x) ((original_component hq _).mp y) ord sum
  omega

/-- The sum is over inaccessible heights only. Each contributes the
shortest possible cost for its own doubled label in the original graph. -/
theorem hidden_weight {q : Nat} (hq : 0<q) :
    (∑ h∈(hiddenRow q).toFinset,witnessCost (original q) (2*h))=16*q*q := by
  let f (i : Nat) := 4+8*i
  have feq : (hiddenRow q).toFinset=(Finset.range (2*q)).image f := by
    ext h
    simp only [List.mem_toFinset,mem_hiddenRow,Finset.mem_image,Finset.mem_range]
    constructor
    · intro w; exact ⟨h/8,by omega,by unfold f; omega⟩
    · rintro ⟨i,hi,rfl⟩; unfold f; omega
  have inj : Function.Injective f := by intro i j e; unfold f at e; omega
  rw [feq,Finset.sum_image inj.injOn,Nat.two_mul,Finset.sum_range_add,←Finset.sum_add_distrib]
  calc
    _ = ∑ _i∈Finset.range q,16*q := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      have a : f i∈hiddenRow q := (mem_hiddenRow ..).mpr (by unfold f; omega)
      have b : f (q+i)∈hiddenRow q := (mem_hiddenRow ..).mpr (by unfold f; omega)
      rw [doubled_hidden_price hq a,doubled_hidden_price hq b]
      unfold f
      omega
    _ = 16*q*q := by simp [Nat.mul_comm]

end
end HiddenDegree.CollapseFamily
