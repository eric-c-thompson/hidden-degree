import HiddenDegree.FourEntryDegrees
import HiddenDegree.SubtreeMinimum

namespace HiddenDegree.FourEntryFamily
open MidpointGraphs Walk EvenShadow SubtreeMinimum
open scoped Classical

private def height (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 8
  | _ => 9

private def model : SimpleGraph (Fin 6) where
  Adj i j := i≠j ∧ height i+height j∈A 1
  symm i j h := ⟨h.1.symm,by simpa [Nat.add_comm] using h.2⟩
  loopless _ h := h.1 rfl

private instance : DecidableRel model.Adj := fun i j =>
  inferInstanceAs (Decidable (i≠j ∧ height i+height j∈A 1))

private theorem distinct : Function.Injective height := by
  have eq : ∀ i j : Fin 6, height i=height j → i=j := by decide
  exact fun i j => eq i j

private def vertex {t} (odd : t%2=1) (i : Fin 6) : vertices (A t) :=
  ⟨t*height i,mem_vertices.mpr ((component odd).mpr (by
    fin_cases i <;> simp [height,V,Nat.mul_comm]))⟩

private theorem inject {t} (odd : t%2=1) : Function.Injective (vertex odd) := by
  intro i j eq
  have e : t*height i=t*height j := congrArg Subtype.val eq
  exact distinct (Nat.eq_of_mul_eq_mul_left (by omega) e)

private theorem surject {t} (odd : t%2=1) : Function.Surjective (vertex odd) := by
  intro z
  have h := (component odd).mp (mem_vertices.mp z.property)
  simp only [V,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h
  · exact ⟨0,Subtype.ext (by simp [vertex,height,h])⟩
  · exact ⟨1,Subtype.ext (by simp [vertex,height,h,Nat.mul_comm])⟩
  · exact ⟨2,Subtype.ext (by simp [vertex,height,h,Nat.mul_comm])⟩
  · exact ⟨3,Subtype.ext (by simp [vertex,height,h,Nat.mul_comm])⟩
  · exact ⟨4,Subtype.ext (by simp [vertex,height,h,Nat.mul_comm])⟩
  · exact ⟨5,Subtype.ext (by simp [vertex,height,h,Nat.mul_comm])⟩

private noncomputable def iso {t} (odd : t%2=1) : model ≃g reachableGraph (A t) where
  toEquiv := Equiv.ofBijective (vertex odd) ⟨inject odd,surject odd⟩
  map_rel_iff' := by
    intro i j
    change (vertex odd i≠vertex odd j ∧ t*height i+t*height j∈A t) ↔
      (i≠j ∧ height i+height j∈A 1)
    rw [← Nat.mul_add,(inject odd).ne_iff]
    have e : Dilation.scale t (A 1)=A t := by simp [A,Dilation.scale,Nat.mul_comm]
    rw [← e]
    simp [Dilation.scale,show t≠0 by omega]

theorem tree {t : Nat} (odd : t%2=1) : (reachableGraph (A t)).IsTree := by
  have card : Nat.card model.edgeSet +1=Nat.card (Fin 6) := by
    simp only [Nat.card_eq_fintype_card]
    decide +kernel
  have conn := reachable_connected (A := A t) (by simp [A])
  exact (iso odd).isTree_iff.mp (SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨(iso odd).connected_iff.mpr conn,card⟩)

theorem distance_four {t : Nat} (odd : t%2=1) :
    originalDistance (odd_real t) (reached_four odd)=4*t := by
  let r := root (odd_real t)
  let v := start (reached_four odd)
  have adj : (reachableGraph (A t)).Adj r v := by
    refine ⟨fun eq => ?_,by change 0+4*t∈A t; simp [A]⟩
    have e : 0=4*t := congrArg Subtype.val eq
    omega
  obtain ⟨p,simple,cost⟩ := distance_attained (tree odd).isConnected r v
  have eq := ((tree odd).existsUnique_path r v).unique simple (SimpleGraph.Walk.IsPath.of_adj adj)
  rw [eq] at cost
  change distance 0 (4*t)+0=originalDistance (odd_real t) (reached_four odd) at cost
  simpa [distance] using cost.symm

theorem weights_four {t : Nat} (odd : t%2=1) :
    weight (odd_real t) (root (odd_real t))=26*t ∧
    weight (odd_real t) (start (reached_four odd))=30*t := by
  have d := degrees t odd
  have o := odd_degree (odd_real t) (tree odd)
  have e := even_degree (odd_real t) (reached_four odd) (tree odd) (unchanged odd)
    (fun _ => (forced odd).mp) (fresh odd)
  rw [distance_four odd] at e
  omega

theorem private_branches {t x y : Nat} (odd : t%2=1)
    (hx : Reaches (A t) 0 x) (hy : Reaches (A t) 0 y) :
    (x+y=5*t → (x=0 ∧ y=5*t) ∨ (x=5*t ∧ y=0)) ∧
    (x+y=18*t → x=9*t ∧ y=9*t) := by
  have a := (component odd).mp hx
  have b := (component odd).mp hy
  simp [V] at a b
  omega

end HiddenDegree.FourEntryFamily
