import HiddenDegree.SubtreeMinimum

namespace HiddenDegree.SubtreeMinimum
open Walk MidpointGraphs EvenShadow CompulsoryEntryTravel
noncomputable section

theorem doubled_forces_vertex {A : List Nat} {H : (reachableGraph A).Subgraph} (full : Emits H)
    (free : ThreeAPFree (vertices A : Set Nat)) (x : vertices A) : x∈H.verts := by
  rcases (full (2*x.val)).mp (mem_vertices.mp x.property).formal with ⟨y,hy,eq⟩ | ⟨e,he,eq⟩
  · have same : y=x := Subtype.ext (by omega)
    simpa [same] using hy
  · induction e using Sym2.ind with
    | _ y z =>
      change y.val+z.val=2*x.val at eq
      have same := threeAPFree_iff_eq_right.mp free y.property x.property z.property (by omega)
      have ne := (H.adj_sub (show H.Adj y z from he)).ne
      exact False.elim (ne (Subtype.ext same))

theorem same_weight {A : List Nat} (hr : OddWalkRealizable A)
    (free : ThreeAPFree (vertices A : Set Nat)) (x : vertices A) :
    weight hr x=weight hr (root hr) := by
  unfold weight
  congr 1
  ext n
  constructor
  · rintro ⟨H,conn,hz,_,full,cost⟩
    exact ⟨H,conn,hz,hz,full,cost⟩
  · rintro ⟨H,conn,hz,_,full,cost⟩
    exact ⟨H,conn,hz,doubled_forces_vertex full free x,full,cost⟩

private theorem displacement {X : Finset Nat} {G : SimpleGraph X} {x y : X} (p : G.Walk x y) :
    y.val ≤ x.val+pathWeight p := by
  induction p with
  | nil => simp [pathWeight]
  | cons adj p ih =>
    simp only [pathWeight,Walk.distance]
    omega

theorem nonpositive {A : List Nat} (hr : OddWalkRealizable A) {u : Nat} (ru : Reaches A 0 u)
    (tree : (reachableGraph A).IsTree) (same : Unchanged A (augmentedSpectrum A u))
    (compulsory : ∀ w,Viable (augmentedSpectrum A u) w → w=u)
    (fresh : ∀ a∈A,2+a≠1+u) (free : ThreeAPFree (vertices A : Set Nat)) :
    PositiveDefect.defect hr ru≤0 := by
  rw [defect hr ru tree same compulsory fresh,same_weight hr free]
  obtain ⟨p,_,w⟩ := distance_attained tree.isConnected (root hr) (start ru)
  have h := displacement p
  change pathWeight p=originalDistance hr ru at w
  change u≤0+pathWeight p at h
  omega

end
end HiddenDegree.SubtreeMinimum
