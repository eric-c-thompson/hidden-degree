import HiddenDegree.Dilation
import HiddenDegree.FiniteEnumeration

/-! The two-pole family of Proposition 4.1. Project the independently
optimized scaled family onto its two poles and leaves. -/
namespace HiddenDegree.TwoPoleDegree
open Walk FigureTwo CollapseComparison CollapseFamily PolynomialBounds PolynomialFibers PolynomialConsequences
noncomputable section

private def projectLabel (a : Nat) := if a=5 ∨ a=10 then 0 else a/8

private theorem project_double {q x : Nat} (hx : x∈core q) :
    projectLabel (2*x) = 2*(x/8) := by
  have := (mem_core ..).mp hx
  unfold projectLabel
  split_ifs <;> omega

private theorem project_step {q x y : Nat} (hx : x∈core q) (hy : y∈core q) (he : x+y∈original q) :
    projectLabel (x+y) = x/8+y/8 ∧ 8*distance (x/8) (y/8) ≤ distance x y := by
  have := (mem_core ..).mp hx
  have := (mem_core ..).mp hy
  have := (mem_original ..).mp he
  unfold projectLabel distance
  split_ifs <;> omega

private theorem projected {q h : Nat} (ks : List Nat) (vertices : ∀ x ∈ h::ks,x∈core q)
    (ok : Valid (original q) h ks) :
    emissions 0 (h/8) (ks.map (·/8)) = (emissions 0 h ks).map projectLabel ∧
    8*length (h/8) (ks.map (·/8)) ≤ length h ks ∧
    endpoint (h/8) (ks.map (·/8)) = endpoint h ks / 8 := by
  induction ks generalizing h with
  | nil =>
    have hd := project_double (vertices _ List.mem_cons_self)
    simp [emissions,length,endpoint,hd]
  | cons k ks ih =>
    obtain ⟨es,b,stop⟩ := ih (h := k) (fun x hx => vertices _ (List.mem_cons_of_mem _ hx))
      (fun n hn => ok _ (by simp [emissions,hn]))
    have hd := project_double (vertices _ List.mem_cons_self)
    obtain ⟨he,bound⟩ := project_step (vertices _ List.mem_cons_self) (vertices k (by simp))
      (ok (h+k) (by simp [emissions]))
    simp only [List.map_cons,emissions,Nat.zero_add,hd,he,es,length,endpoint,
      Nat.mul_add,stop]
    exact ⟨trivial,Nat.add_le_add bound b,trivial⟩

private theorem projecting_labels (q a : Nat) :
    a∈(original q).map projectLabel ↔ a∈twoPoleLabels q := by
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp hn with rfl | h
    · exact (mem_twoPoleLabels ..).mpr (Or.inl rfl)
    rcases List.mem_cons.mp h with rfl | h
    · exact (mem_twoPoleLabels ..).mpr (Or.inl rfl)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    simpa [projectLabel,show 8*k≠5 by omega,show 8*k≠10 by omega] using hk
  · intro h
    exact List.mem_map.mpr ⟨8*a,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,h,rfl⟩)),
      by simp [projectLabel,show 8*a≠5 by omega,show 8*a≠10 by omega]⟩

private theorem project_tour {q : Nat} (hq : 0<q) (ks : List Nat) (adm : OddAdmissible ks)
    (support : ∀ n,n∈emissions 0 0 ks ↔ n∈original q) :
    OddAdmissible (ks.map (·/8)) ∧ (∀ n,n∈emissions 0 0 (ks.map (·/8)) ↔ n∈twoPoleLabels q) ∧
      8*length 0 (ks.map (·/8)) ≤ length 0 ks := by
  have root : Reaches (original q) 0 0 := .refl ((mem_original ..).mpr (by omega))
  have reach := walk_vertices_reachable ks root (fun n => (support n).mp)
  obtain ⟨es,b,stop⟩ := projected ks (fun x hx => (original_component hq x).mp (reach x hx))
    (fun n => (support n).mp)
  change endpoint 0 ks = 0 at adm
  refine ⟨by simpa [OddAdmissible,adm] using stop,?_,b⟩
  intro n
  change n∈emissions 0 (0/8) _ ↔ _
  rw [es,← projecting_labels q n]
  simp only [List.mem_map,support]

theorem realizable {q : Nat} (hq : 0<q) : OddWalkRealizable (twoPoleLabels q) := by
  obtain ⟨ks,adm,supp⟩ := original_realizable hq
  obtain ⟨ha,hs,_⟩ := project_tour hq ks adm supp
  exact ⟨_,ha,hs⟩

theorem formal_heights (q x : Nat) : 2*x∈twoPoleLabels q ↔
    x=0 ∨ x=2*q ∨ (x%2=1 ∧ x<2*q) := by rw [mem_twoPoleLabels]; omega

theorem all_reachable {q : Nat} (hq : 0<q) (x : Nat) (formal : 2*x∈twoPoleLabels q) :
    Reaches (twoPoleLabels q) 0 x := by
  have root : Reaches (twoPoleLabels q) 0 0 := .refl ((mem_twoPoleLabels ..).mpr (by omega))
  have leaf (h) (odd : h%2=1) (lt : h<2*q) : Reaches (twoPoleLabels q) 0 h :=
    .step root ((formal_heights ..).mpr (by omega)) (by omega) ((mem_twoPoleLabels ..).mpr (by omega))
  rcases (formal_heights ..).mp formal with rfl | rfl | ⟨odd,lt⟩
  · exact root
  · exact .step (leaf 1 (by decide) (by omega)) formal (by omega) ((mem_twoPoleLabels ..).mpr (by omega))
  · exact leaf x odd lt

private theorem attach_pendant {q : Nat} (ks : List Nat) (adm : OddAdmissible ks)
    (support : ∀ n,n∈emissions 0 0 ks ↔ n∈twoPoleLabels q) :
    11+8*length 0 ks ∈ walkCosts (original q) := by
  have end8 := Dilation.endpoint_scale 8 0 ks
  have emit := Dilation.emissions_scale 8 0 ks
  have cost := Dilation.length_scale 8 0 ks
  change endpoint 0 ks=0 at adm
  simp only [Nat.mul_zero,adm] at end8 emit cost
  refine ⟨5::0::Dilation.scale 8 ks,end8,?_,?_⟩
  · simp [length,distance,cost]
    omega
  · intro n
    change n∈0::5::10::5::emissions 0 0 (Dilation.scale 8 ks) ↔ n∈original q
    rw [emit]
    simp only [original,List.mem_cons,Dilation.scale,List.mem_map,support]
    have hz : 0∈twoPoleLabels q := (mem_twoPoleLabels ..).mpr (Or.inl rfl)
    constructor <;> intro h <;> grind

theorem maximum_count {q : Nat} (hq : 0<q) : (actualOddLabels (twoPoleLabels q)).sup id = 4*q+1 := by
  have hm : 4*q+1∈actualOddLabels (twoPoleLabels q) :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨4*q,(mem_twoPoleLabels ..).mpr (Or.inr (Or.inl rfl)),by omega⟩)
  refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := id) hm)
  intro a ha
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have := (mem_twoPoleLabels ..).mp hn
  dsimp
  omega

theorem exact_degree {q : Nat} (hq : 0<q) :
    minimumDegree (actualOddLabels (twoPoleLabels q)) (odd_spectrum_realizable (realizable hq)) =
      1+2*q*q+(if q%2=1 then 2*q else 0) := by
  rw [odd_minimum_degree (realizable hq)]
  let k := q*q+(if q%2=1 then q else 0)
  have old : minimum (original q) (original_realizable hq) = 16*k+11 := by
    rw [old_exact hq]
    dsimp [k]
    split_ifs <;> ring
  have expr : 1+2*q*q+(if q%2=1 then 2*q else 0) = 1+2*k := by dsimp [k]; split_ifs <;> ring
  rw [expr]
  obtain ⟨base,adm,bd,bs⟩ := minimum_attained (realizable hq)
  have lb := Nat.sInf_le (attach_pendant base adm bs)
  change minimum (original q) (original_realizable hq) ≤ _ at lb
  rw [old] at lb
  obtain ⟨ts,closed,td,supp⟩ := minimum_attained (original_realizable hq)
  obtain ⟨ce,hs,projectedBound⟩ := project_tour hq ts closed supp
  have feasible : 1+length 0 (ts.map (·/8))∈walkCosts (twoPoleLabels q) := ⟨_,ce,rfl,hs⟩
  have ub := Nat.sInf_le feasible
  change minimum _ (realizable hq) ≤ _ at ub
  have evenLength := Enumeration.cost_upward 0 (ts.map (·/8))
  change endpoint 0 (ts.map (·/8))=0 at ce
  rw [ce] at evenLength
  rw [old] at td
  omega

theorem scaled_pendant_formula {q : Nat} (hq : 0<q) :
    minimumDegree (originalSpectrum q) (original_real hq) =
      11+8*(minimumDegree (actualOddLabels (twoPoleLabels q)) (odd_spectrum_realizable (realizable hq))-1) := by
  rw [original_degree hq,exact_degree hq]
  rw [show 1+2*q*q+(if q%2=1 then 2*q else 0)-1 =
    2*q*q+(if q%2=1 then 2*q else 0) by omega]
  split_ifs <;> ring

end
end HiddenDegree.TwoPoleDegree
