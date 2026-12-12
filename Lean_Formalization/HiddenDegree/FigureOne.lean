import HiddenDegree.LadderEdges

/-! Figure 1 is the same labeled diagram for every four-center ladder.
Nodes 0–3, 4–7, and 8–10 are its top, middle, and bottom rows. -/
namespace HiddenDegree.FigureOne
open Walk LadderHeights LadderEdges

def col (i : Fin 11) : Fin 4 := ([0,1,2,3,0,1,2,3,1,2,3] : List (Fin 4)).get i
def off (i : Fin 11) : ℤ := ([0,0,0,0,4,-4,4,-4,4,-4,4] : List ℤ).get i
def edges : List (Fin 11 × Fin 11) :=
  [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(8,9),(9,10),(0,4),(5,8),(6,9),(7,10)]

private theorem offsets : ∀ i, (off i = -4 ∧ col i ≠ 0) ∨ off i=0 ∨ off i=4 := by decide
private theorem distinguish : ∀ i j, col i=col j → off i=off j → i=j := by decide
private theorem catalogue : ∀ k : Fin 4,
    (∃ i,col i=k ∧ off i=0) ∧ (∃ i,col i=k ∧ off i=4) ∧ (k≠0 → ∃ i,col i=k ∧ off i = -4) := by decide

def height {H} (C : Centers 3 H) (i : Fin 11) := ((C.v (col i):ℤ)+off i).toNat

theorem coordinate {H} (C : Centers 3 H) (i : Fin 11) : (height C i:ℤ)=(C.v (col i):ℤ)+off i := by
  unfold height; apply Int.toNat_of_nonneg
  rcases offsets i with ⟨eq,ne⟩ | eq | eq
  · have pos : 0 < (col i).val := by by_contra! zero; exact ne (Fin.ext (by omega))
    have n := positive_center C (show (col i).val ≤ 3 by omega) pos
    omega
  all_goals omega

private theorem group_of {H} (C : Centers 3 H) (i : Fin 11) : height C i∈group C.v (col i) := by
  have h := coordinate C i
  rw [mem_group]
  rcases offsets i with ⟨e,ne⟩ | e | e
  · have pos : 0 < (col i).val := by by_contra! z; exact ne (Fin.ext (by omega))
    exact Or.inl ⟨pos,by omega⟩
  all_goals omega

theorem injective {H} (C : Centers 3 H) : Function.Injective (height C) := by
  intro i j eq
  have g := group_of C i
  rw [eq] at g
  have same := group_unique C (show (col i).val ≤ 3 by omega) (show (col j).val ≤ 3 by omega) g (group_of C j)
  have hi := coordinate C i
  have hj := coordinate C j
  rw [same] at hi
  exact distinguish _ _ (Fin.ext same) (by omega)

theorem vertex_table {H} (C : Centers 3 H) (x : Nat) :
    Reaches (labels C.v 3) 0 x ↔ ∃ i, height C i=x := by
  rw [component]
  constructor
  · intro hx
    obtain ⟨k,hk,g⟩ := mem_intended.mp hx
    let c : Fin 4 := ⟨k,by omega⟩
    obtain ⟨center,upper,lower⟩ := catalogue c
    have recover {o : ℤ} (found : ∃ i,col i=c ∧ off i=o) (coord : (x:ℤ)=(C.v k:ℤ)+o) : ∃ i,height C i=x := by
      obtain ⟨i,hc,ho⟩ := found
      have e := coordinate C i; rw [hc,ho] at e
      change (height C i:ℤ)=(C.v k:ℤ)+o at e
      exact ⟨i,by omega⟩
    rcases mem_group.mp g with ⟨pos,rfl⟩ | rfl | rfl
    · have h := positive_center C hk pos
      exact recover (lower (fun e => by have := congrArg Fin.val e; change k=0 at this; omega)) (by omega)
    · exact recover center (by omega)
    · exact recover upper (by omega)
  · rintro ⟨i,rfl⟩; exact mem_intended.mpr ⟨_,by omega,group_of C i⟩

private theorem edge_indices : ∀ (i j : Fin 11) (_ : i<j),
    ((col i=0 ∧ col j=0 ∧ off i+off j=4) ∨
    (col i=col j ∧ 0<(col i).val ∧ off i+off j=0) ∨
    (((col i).val+1=(col j).val ∨ (col j).val+1=(col i).val) ∧ off i+off j=0)) ↔ (i,j)∈edges := by decide

theorem edge_table {H} (C : Centers 3 H) (i j : Fin 11) (order : i<j) :
    height C i+height C j∈labels C.v 3 ↔ (i,j)∈edges := by
  rw [← edge_indices i j order,edge_iff C (show (col i).val ≤ 3 by omega) (show (col j).val ≤ 3 by omega)
    (group_of C i) (group_of C j) (fun h => order.ne (injective C h))]
  have a := coordinate C i
  have b := coordinate C j
  have rootSum (hi : (col i).val=0) (hj : (col j).val=0) :
      height C i+height C j=4 ↔ off i+off j=4 := by
    rw [hi,C.origin] at a; rw [hj,C.origin] at b; omega
  have chord (eq : (col i).val=(col j).val) :
      height C i+height C j=2*C.v (col i) ↔ off i+off j=0 := by
    rw [← eq] at b; omega
  have along : height C i+height C j=C.v (col i)+C.v (col j) ↔ off i+off j=0 := by omega
  simp only [Fin.ext_iff,Fin.val_zero]
  constructor
  · rintro (⟨hi,hj,sum⟩ | ⟨eq,pos,sum⟩ | ⟨adj,sum⟩)
    · exact Or.inl ⟨hi,hj,(rootSum hi hj).mp sum⟩
    · exact Or.inr (Or.inl ⟨eq,pos,(chord eq).mp sum⟩)
    · exact Or.inr (Or.inr ⟨adj,along.mp sum⟩)
  · rintro (⟨hi,hj,sum⟩ | ⟨eq,pos,sum⟩ | ⟨adj,sum⟩)
    · exact Or.inl ⟨hi,hj,(rootSum hi hj).mpr sum⟩
    · exact Or.inr (Or.inl ⟨eq,pos,(chord eq).mpr sum⟩)
    · exact Or.inr (Or.inr ⟨adj,along.mpr sum⟩)

/-- All horizontal segments spanning the same two columns carry the
same label, and each positive-column chord carries the doubled center. -/
theorem drawn_labels {H} (C : Centers 3 H) {i j : Fin 11} (edge : (i,j)∈edges) :
    height C i+height C j = if col i=0 ∧ col j=0 then 4 else C.v (col i)+C.v (col j) := by
  have ord : ∀ a b : Fin 11, (a,b)∈edges → a<b := by decide
  have e := (edge_indices i j (ord i j edge)).mpr edge
  have hi := coordinate C i
  have hj := coordinate C j
  rcases e with ⟨a,b,o⟩ | ⟨_,pos,o⟩ | ⟨adj,o⟩
  · rw [if_pos ⟨a,b⟩]
    simp only [a,b,Fin.val_zero,C.origin,Nat.cast_zero,zero_add] at hi hj
    omega
  · rw [if_neg (by rintro ⟨z,_⟩; rw [z] at pos; exact Nat.lt_irrefl _ pos)]; omega
  · rw [if_neg (by rintro ⟨x,y⟩; simp [x,y] at adj)]; omega

end HiddenDegree.FigureOne
