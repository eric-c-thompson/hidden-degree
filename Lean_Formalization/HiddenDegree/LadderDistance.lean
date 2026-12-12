import HiddenDegree.LadderTravel
import HiddenDegree.LadderTour
import HiddenDegree.PositiveDefect

namespace HiddenDegree.LadderDistance
open Walk LadderHeights LadderTravel GridBands EvenShadow MidpointGraphs PolynomialFibers PolynomialBounds
noncomputable section

theorem center_reached {n H} (C : Centers n H) {i} (hi : i ≤ n) : Reaches (labels C.v n) 0 (C.v i) :=
  (component C _).mpr (mem_intended.mpr ⟨i,hi,mem_group.mpr (Or.inr (Or.inl rfl))⟩)

private def vertex {n H} (C : Centers n H) (i : Nat) (hi : i ≤ n) : vertices (labels C.v n) :=
  ⟨C.v i,mem_vertices.mpr (center_reached C hi)⟩

private theorem concat_weight {X : Finset Nat} {G : SimpleGraph X} {x y z : X}
    (p : G.Walk x y) (e : G.Adj y z) : pathWeight (p.concat e)=pathWeight p+distance y.val z.val := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat,pathWeight]
  | cons a p ih => simp [SimpleGraph.Walk.concat_cons,pathWeight,ih,Nat.add_assoc]

private theorem central_walk {n H} (C : Centers n H) (i : Nat) (hi : i ≤ n) :
    ∃ p : (reachableGraph (labels C.v n)).Walk (vertex C 0 (by omega)) (vertex C i hi),
    p.IsPath ∧ pathWeight p=GridBands.length C.v i ∧ ∀ z∈p.support,∃ k ≤ i,z.val=C.v k := by
  induction i with
  | zero =>
    refine ⟨.nil,SimpleGraph.Walk.IsPath.nil,by simp [pathWeight,GridBands.length],?_⟩
    intro z hz
    obtain rfl : z=vertex C 0 hi := by simpa using hz
    exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨p,path,cost,verts⟩ := ih (by omega)
    have edge : (reachableGraph (labels C.v n)).Adj (vertex C i (by omega)) (vertex C (i+1) hi) := by
      refine ⟨fun eq => ?_,mem_labels.mpr (Or.inr (Or.inr ⟨i,hi,rfl⟩))⟩
      have := C.injective i (by omega) (i+1) hi (congrArg Subtype.val eq)
      omega
    have fresh : vertex C (i+1) hi∉p.support := by
      intro mem
      obtain ⟨k,hk,eq⟩ := verts _ mem
      have := C.injective (i+1) hi k (by omega) eq
      omega
    refine ⟨p.concat edge,path.concat fresh edge,?_,?_⟩
    · rw [concat_weight,cost]
      exact (Finset.sum_range_succ (fun k => distance (C.v k) (C.v (k+1))) i).symm
    · intro z hz
      simp only [SimpleGraph.Walk.support_concat,List.concat_eq_append,List.mem_append,List.mem_singleton] at hz
      rcases hz with old | rfl
      · obtain ⟨k,hk,eq⟩ := verts _ old
        exact ⟨k,by omega,eq⟩
      · exact ⟨_,le_rfl,rfl⟩

private theorem graph_cost {n H} (C : Centers n H) {x y : vertices (labels C.v n)}
    (p : (reachableGraph (labels C.v n)).Walk x y) :
    |potential C x.val-potential C y.val|≤(pathWeight p:ℤ) := by
  induction p with
  | nil => simp [pathWeight]
  | @cons a b c e p ih =>
    have vertices (v : vertices (labels C.v n)) := (component C _).mp (mem_vertices.mp v.property)
    have step := step_bound C (vertices a) (vertices b) e.2
    have tri := abs_sub_le (potential C a.val) (potential C b.val) (potential C c.val)
    simp only [pathWeight,Nat.cast_add]; omega

theorem exact_distance {n H} (C : Centers n H) :
    originalDistance (realizable C) (center_reached C (Nat.le_refl n))=GridBands.length C.v n := by
  have z : 0∈labels C.v n := ((root_component_criterion _).mp (realizable C)).1
  let root : vertices (labels C.v n) := ⟨0,mem_vertices.mpr (.refl (by simpa using z))⟩
  have root_eq : root=vertex C 0 (Nat.zero_le _) := Subtype.ext C.origin.symm
  change pathDistance _ root (vertex C n (Nat.le_refl n))=_
  rw [root_eq]
  obtain ⟨p,hp,cost,_⟩ := central_walk C n (Nat.le_refl n)
  refine le_antisymm (Nat.sInf_le ⟨p,hp,cost⟩) ?_
  obtain ⟨q,_,hq⟩ := distance_attained (reachable_connected z) (vertex C 0 (Nat.zero_le _)) (vertex C n (Nat.le_refl n))
  have b := graph_cost C q
  change |potential C (C.v 0)-potential C (C.v n)|≤_ at b
  rw [center_potential C (Nat.zero_le _),center_potential C (Nat.le_refl _),hq] at b
  have l0 : GridBands.length C.v 0=0 := by simp [GridBands.length]
  rw [l0] at b
  have := (abs_le.mp b).1
  omega

theorem defect_bounds {n H} (C : Centers n H) (hn : 0 < n) :
    let D := PositiveDefect.defect (realizable C) (center_reached C (Nat.le_refl n))
    let L : ℤ := GridBands.length C.v n
    (C.v n:ℤ)+L-48*(n:ℤ)-8 ≤ D ∧ D ≤ (C.v n:ℤ)+L := by
  have eu := LadderTour.odd_upper C
  have el := even_lower C hn
  have du := PositiveDefect.distance_upper (realizable C) (center_reached C (Nat.le_refl n))
  rw [exact_distance] at du
  refine ⟨?_,du⟩
  dsimp only
  unfold PositiveDefect.defect
  dsimp only at el
  omega

end
end HiddenDegree.LadderDistance
