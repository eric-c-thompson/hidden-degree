import HiddenDegree.PrimitiveLanes

/-! The spanning tree used before the explicit three-excursion improvement.
All bounds and graph assertions here hold at every positive parameter. -/
namespace HiddenDegree.PrimitiveCertificateTree
open FigureTwo CollapseFamily

set_option maxHeartbeats 2500000

def parent (q y : Nat) : Nat :=
  if y=16*q then y-8
  else if y%8=4 then (if y=12 then 4 else y-16)
  else y-32

def vertices (q : Nat) := (core q).toFinset ∪ (hiddenRow q).toFinset

theorem vertex_iff (q y : Nat) :
    y∈vertices q ↔ y=0 ∨ y=5 ∨ y=16*q ∨
      (y%16=8 ∧ y<16*q) ∨ (y%8=4 ∧ y<16*q) := by
  simp only [vertices,Finset.mem_union,List.mem_toFinset,mem_core,mem_hiddenRow,or_assoc]

theorem tree_edge_iff {q : Nat} (hq : 0<q) (x y : Nat) :
    (x,y)∈edges q ↔ y∈vertices q ∧ y≠0 ∧ x=parent q y := by
  simp only [edges,List.mem_toFinset,List.mem_append,List.mem_cons,Prod.mk.injEq,
    List.not_mem_nil,or_false,or_assoc]
  rw [new_lanes]
  have pair := old_lanes q x y
  rw [← @or_assoc ((x,y)∈lane (2*q) 1 8 true) ((x,y)∈lane (2*q) 3 8 true) _,pair,
    vertex_iff]
  unfold parent
  split_ifs <;> omega

theorem parent_valid {q y : Nat} (hq : 0<q) (hy : y∈vertices q) (nz : y≠0) :
    parent q y∈vertices q ∧ parent q y<y ∧ parent q y+y∈enlarged q := by
  rw [vertex_iff] at hy
  rw [vertex_iff]
  simp only [enlarged,List.mem_cons,mem_original]
  unfold parent
  split_ifs <;> omega

theorem vertex_set {q : Nat} (hq : 0<q) : nodes q = vertices q := by
  ext y
  constructor
  · simp only [nodes,Finset.mem_union,Finset.mem_image]
    rintro (⟨⟨a,b⟩,e,rfl⟩|⟨⟨a,b⟩,e,rfl⟩)
    · obtain ⟨hb,nz,rfl⟩ := (tree_edge_iff hq a b).mp e
      exact (parent_valid hq hb nz).1
    · exact ((tree_edge_iff hq a b).mp e).1
  · intro hy
    by_cases z : y=0
    · subst y
      have e : (0,5)∈edges q := by simp [edges]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,e,rfl⟩)
    · have e := (tree_edge_iff hq (parent q y) y).mpr ⟨hy,z,rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,e,rfl⟩)

private def branch (q y : Nat) := (parent q y,y)

private theorem branch_injective (q : Nat) : Function.Injective (branch q) :=
  fun _ _ e => congrArg Prod.snd e

private theorem branches {q : Nat} (hq : 0<q) :
    edges q = ((vertices q).erase 0).image (branch q) := by
  ext ⟨x,y⟩
  rw [tree_edge_iff hq,Finset.mem_image]
  constructor
  · rintro ⟨v,n,rfl⟩
    exact ⟨y,Finset.mem_erase.mpr ⟨n,v⟩,rfl⟩
  · rintro ⟨z,h,e⟩
    obtain ⟨n,v⟩ := Finset.mem_erase.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (parent q z,z)=(x,y) from e)
    exact ⟨v,n,rfl⟩

theorem emission_set {q : Nat} (hq : 0<q) :
    emitted q = (enlarged q).toFinset := by
  ext n
  rw [emitted,vertex_set hq,Finset.mem_union,List.mem_toFinset]
  constructor
  · rintro (h|h)
    · obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp h
      rw [vertex_iff] at v
      simp only [enlarged,List.mem_cons,mem_original]
      omega
    · obtain ⟨⟨x,y⟩,e,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨v,nz,rfl⟩ := (tree_edge_iff hq x y).mp e
      exact (parent_valid hq v nz).2.2
  · intro h
    by_cases special : n=4 ∨ n=5
    · right
      apply Finset.mem_image.mpr
      rcases special with rfl|rfl
      · exact ⟨(0,4),by simp [edges],rfl⟩
      · exact ⟨(0,5),by simp [edges],rfl⟩
    · left
      simp only [enlarged,List.mem_cons,mem_original] at h
      exact Finset.mem_image.mpr ⟨n/2,(vertex_iff ..).mpr (by omega),by omega⟩

theorem tree_weight {q : Nat} (hq : 0<q) : cost q ≤ 64*q+64 := by
  let C := (core q).toFinset.erase 0
  let H := (hiddenRow q).toFinset
  let w := fun y => y-parent q y
  have partition : (vertices q).erase 0=C∪H := by
    ext y
    simp only [vertices,C,H,Finset.mem_erase,Finset.mem_union,List.mem_toFinset,mem_hiddenRow,mem_core]
    omega
  have c : C.card≤q+2 := by
    have size : (core q).toFinset.card ≤ q+3 :=
      (List.toFinset_card_le _).trans (by simp [core,oddNumbers])
    have e := Finset.card_erase_add_one (s:=(core q).toFinset)
      (show 0∈(core q).toFinset by simp [core])
    unfold C
    omega
  have h : H.card≤2*q := by
    simpa [H,hiddenRow,oddNumbers] using List.toFinset_card_le (hiddenRow q)
  have cmax := Finset.sum_le_card_nsmul C w 32 (by
    intro y _
    unfold w parent
    split_ifs <;> omega)
  have hmax := Finset.sum_le_card_nsmul H w 16 (by
    intro y hy
    have hy' := (mem_hiddenRow y q).mp (List.mem_toFinset.mp hy)
    unfold w parent
    split_ifs <;> omega)
  rw [smul_eq_mul] at cmax hmax
  change (∑ y∈C,w y) ≤ C.card*32 at cmax
  change (∑ y∈H,w y) ≤ H.card*16 at hmax
  have bill := Finset.sum_union_inter (s₁:=C) (s₂:=H) (f:=w)
  rw [cost,branches hq,Finset.sum_image (branch_injective q).injOn,partition]
  change ∑ y∈C∪H,w y ≤ 64*q+64
  omega

theorem tree_checks {q : Nat} (hq : 0<q) : Checks q := by
  apply checks_of_list
  unfold listChecks
  rw [vertex_set hq]
  have root : 0∈vertices q := (vertex_iff ..).mpr (Or.inl rfl)
  refine ⟨root,?_,⟨?_,?_⟩,emission_set hq,(tree_weight hq).trans (by omega)⟩
  · intro y v nz
    obtain ⟨p,lt,_⟩ := parent_valid hq v nz
    exact ⟨_,p,lt,(tree_edge_iff hq _ _).mpr ⟨v,nz,rfl⟩⟩
  · rintro ⟨x,y⟩ e
    obtain ⟨v,nz,rfl⟩ := (tree_edge_iff hq x y).mp e
    exact (parent_valid hq v nz).2.1
  · rw [branches hq,Finset.card_image_of_injective _ (branch_injective q)]
    exact Finset.card_erase_add_one root

theorem spanning_tree {q : Nat} (hq : 0<q) :
    (graph q).IsTree ∧ nodes q = (core q).toFinset ∪ (hiddenRow q).toFinset ∧
    emitted q = (enlarged q).toFinset ∧ cost q ≤ 64*q+64 :=
  ⟨tree_of_check (tree_checks hq),vertex_set hq,emission_set hq,tree_weight hq⟩

end HiddenDegree.PrimitiveCertificateTree
