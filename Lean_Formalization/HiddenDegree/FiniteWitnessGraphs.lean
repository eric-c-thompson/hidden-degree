import HiddenDegree.ExtremalWitnesses

namespace HiddenDegree.ExtremalWitnesses
open Walk

def oddVertices := formalVertices (oddCounts.map (·-1))
def evenVertices := (formalVertices evenCounts).filter (fun h => decide (0<h))

theorem odd_vertices (h : Nat) : h∈oddVertices ↔ 1+2*h∈oddCounts := by
  have shift : (oddCounts.map (·-1)).map (1+·)=oddCounts := by decide
  change h∈formalVertices _ ↔ _
  rw [mem_formalVertices]
  calc
    _ ↔ 1+2*h∈(oddCounts.map (·-1)).map (1+·) := by simp
    _ ↔ _ := by rw [shift]

theorem even_vertices (h : Nat) : h∈evenVertices ↔ 0<h ∧ 2*h∈evenCounts := by
  simp [evenVertices,mem_formalVertices,and_comm]

def allowedEdges (ε : Nat) (v counts : List Nat) : List (Nat × Nat) :=
  v.flatMap fun x => ((v.filter fun y => decide (x<y ∧ ε+x+y∈counts)).map fun y => (x,y))

theorem edge_membership (ε x y : Nat) (v counts : List Nat) :
    (x,y)∈allowedEdges ε v counts ↔ x∈v ∧ y∈v ∧ x<y ∧ ε+x+y∈counts := by
  simp [allowedEdges]

def evenEdges := allowedEdges 0 evenVertices evenCounts
def oddEdges := allowedEdges 1 oddVertices oddCounts

theorem even_graph :
    evenVertices=[1,2,4,7,9,12,13] ∧
    evenEdges=[(1,7),(1,12),(1,13),(2,12),(4,9),(4,13)] ∧
    (evenEdges.map fun p => distance p.1 p.2).sum=53 := by decide

theorem odd_graph :
    oddVertices=[0,1,3,4,8,9,11,12] ∧
    oddEdges=[(0,8),(0,9),(0,11),(1,4),(1,8),(3,8),(4,12)] ∧
    (oddEdges.map fun p => distance p.1 p.2).sum=51 := by decide

private theorem regular_emit (ε h : Nat) (ks : List Nat) (x : Nat) (hx : x∈h::ks) :
    ε+2*x∈emissions ε h ks := by
  induction ks generalizing h with
  | nil => obtain rfl := List.mem_singleton.mp hx; simp [emissions]
  | cons k ks ih =>
    rcases List.mem_cons.mp hx with rfl | t
    · exact vertex_emission .. 
    · simp [emissions,ih k t]

private theorem emitted_pair (ε h : Nat) (ks : List Nat) (m : Nat) (hm : m∈emissions ε h ks) :
    ∃ x∈h::ks, ∃ y∈h::ks, ε+x+y=m := by
  induction ks generalizing h with
  | nil =>
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨h,by simp,h,by simp,by omega⟩
  | cons k ks ih =>
    rcases List.mem_cons.mp hm with rfl | t
    · exact ⟨h,by simp,h,by simp,by omega⟩
    rcases List.mem_cons.mp t with rfl | t
    · exact ⟨h,by simp,k,by simp,rfl⟩
    obtain ⟨x,hx,y,hy,eq⟩ := ih k t
    exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,eq⟩

private def onlyVia (ε : Nat) (v : List Nat) (m t : Nat) : Bool :=
  v.all fun x => v.all fun y => decide (ε+x+y=m → x=t ∨ y=t)

private theorem visit {ε m t : Nat} {v : List Nat} (checked : onlyVia ε v m t=true)
    {h : Nat} {ks : List Nat} (vertices : ∀ x∈h::ks,x∈v) (member : m∈emissions ε h ks) :
    t∈h::ks := by
  obtain ⟨x,hx,y,hy,eq⟩ := emitted_pair ε h ks m member
  have pair := List.all_eq_true.mp (List.all_eq_true.mp checked x (vertices x hx)) y (vertices y hy)
  rcases of_decide_eq_true pair eq with rfl | rfl
  · exact hx
  · exact hy

theorem odd_forced (ks : List Nat) (full : ∀ n,n∈emissions 1 0 ks ↔ n∈oddCounts) :
    3∈ks ∧ 9∈ks ∧ 11∈ks ∧ 12∈ks := by
  have verts (x : Nat) (hx : x∈0::ks) := (odd_vertices x).mpr ((full _).mp (regular_emit 1 0 ks x hx))
  have leaf (m t : Nat) (cert : onlyVia 1 oddVertices m t=true) (label : m∈oddCounts) (pos : t≠0) : t∈ks := by
    exact (List.mem_cons.mp (visit cert verts ((full m).mpr label))).resolve_left pos
  exact ⟨leaf 7 3 (by decide) (by decide) (by decide),leaf 19 9 (by decide) (by decide) (by decide),
    leaf 23 11 (by decide) (by decide) (by decide),leaf 25 12 (by decide) (by decide) (by decide)⟩

theorem even_forced (ks : List Nat) (adm : EvenAdmissible ks)
    (full : ∀ n,n∈emissions 0 0 ks ↔ n∈evenCounts) :
    ∃ tail,ks=7::tail ∧ 2∈tail ∧ 9∈tail ∧ 100≤length 7 tail := by
  cases ks with
  | nil => exact False.elim (by have h := adm.1; contradiction)
  | cons k tail =>
    have verts (x : Nat) (hx : x∈k::tail) : x∈evenVertices :=
      (even_vertices x).mpr ⟨adm.2 x hx,(full _).mp (by simpa using regular_emit 0 0 (k::tail) x (List.mem_cons_of_mem _ hx))⟩
    have absent : 7∉emissions 0 k tail := by
      intro yes
      obtain ⟨x,hx,y,hy,sum⟩ := emitted_pair 0 k tail 7 yes
      have cert : evenVertices.all (fun x => evenVertices.all (fun y => decide (x+y≠7)))=true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert x (verts x hx)) y (verts y hy)) (by omega)
    have seven := (full 7).mpr (by decide)
    obtain rfl : k=7 := by simpa [emissions,absent,eq_comm] using seven
    have two := visit (show onlyVia 0 evenVertices 4 2=true by decide) verts
      (show 4∈emissions 0 7 tail by simpa [emissions] using (full 4).mpr (by decide))
    have nine := visit (show onlyVia 0 evenVertices 18 9=true by decide) verts
      (show 18∈emissions 0 7 tail by simpa [emissions] using (full 18).mpr (by decide))
    have cost := even_optimal _ adm full
    change 108≤1+(7+length 7 tail) at cost
    exact ⟨tail,rfl,by simpa using two,by simpa using nine,by omega⟩

end HiddenDegree.ExtremalWitnesses
