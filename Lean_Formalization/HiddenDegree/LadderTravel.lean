import HiddenDegree.LadderEntry

namespace HiddenDegree.LadderTravel
open Walk LadderHeights LadderEdges LadderEntry EvenShadow PolynomialFibers PolynomialBounds
open scoped Classical
noncomputable section

/-- Signed distance along the central path, and a lower distance bound
along the outer path using the eight-unit uncertainty at each boundary. -/
def level {n H} (C : Centers n H) (x : Nat) :=
  if h : ∃ i ≤ n,x∈group C.v i then h.choose else 0

private theorem level_eq {n H} (C : Centers n H) {i x : Nat} (hi : i ≤ n) (hx : x∈group C.v i) :
    level C x=i := by
  have e : ∃ j ≤ n,x∈group C.v j := ⟨i,hi,hx⟩
  rw [level,dif_pos e]
  exact group_unique C e.choose_spec.1 hi e.choose_spec.2 hx

def potential {n H} (C : Centers n H) (x : Nat) : ℤ :=
  let i := level C x
  let L : ℤ := GridBands.length C.v i
  if x=C.v i then L else 8*(i:ℤ)-L

private theorem at_group {n H} (C : Centers n H) {i x : Nat} (hi : i ≤ n) (hx : x∈group C.v i) :
    potential C x = if x=C.v i then (GridBands.length C.v i:ℤ)
      else 8*(i:ℤ)-(GridBands.length C.v i:ℤ) := by simp [potential,level_eq C hi hx]

theorem center_potential {n H} (C : Centers n H) {i} (hi : i ≤ n) :
    potential C (C.v i)=(GridBands.length C.v i:ℤ) := by
  rw [at_group C hi (mem_group.mpr (Or.inr (Or.inl rfl))),if_pos rfl]

private theorem adjacent_bound {n H} (C : Centers n H) {i x y : Nat} (hi : i < n)
    (hx : x∈group C.v i) (hy : y∈group C.v (i+1)) (sum : x+y=C.v i+C.v (i+1)) :
    |potential C x-potential C y|≤(distance x y:ℤ) := by
  have nx := near_center hx
  have ny := near_center hy
  have ne : C.v i≠C.v (i+1) := fun e => by have := C.injective i (by omega) (i+1) hi e; omega
  have m := C.multiple i
  have m' := C.multiple (i+1)
  have eq : GridBands.length C.v (i+1) = GridBands.length C.v i+distance (C.v i) (C.v (i+1)) :=
    Finset.sum_range_succ ..
  rw [at_group C (i := i) (Nat.le_of_lt hi) hx,at_group C (i := i+1) hi hy,eq]
  rw [abs_le]
  simp only [Nat.succ_eq_add_one,distance,Nat.cast_add,Nat.cast_one] at *
  split_ifs <;> omega

theorem step_bound {n H} (C : Centers n H) {x y : Nat} (hx : x∈intended C.v n)
    (hy : y∈intended C.v n) (edge : x+y∈labels C.v n) :
    |potential C x-potential C y|≤(distance x y:ℤ) := by
  by_cases same : x=y
  · subst y; simp [distance]
  obtain ⟨i,hi,gx⟩ := mem_intended.mp hx
  obtain ⟨j,hj,gy⟩ := mem_intended.mp hy
  rcases (edge_iff C hi hj gx gy same).mp edge with ⟨rfl,rfl,_⟩ | ⟨indices,pos,sum⟩ | ⟨adj,sum⟩
  · simp [at_group C hi gx,at_group C hj gy,GridBands.length]
  · subst j
    have a : x≠C.v i := by omega
    have b : y≠C.v i := by omega
    simp [at_group C hi gx,at_group C hj gy,a,b]
  · rcases adj with rfl | rfl
    · exact adjacent_bound C hj gx gy sum
    · rw [abs_sub_comm,show distance x y=distance y x from Nat.add_comm ..]
      exact adjacent_bound C hi gy gx (by omega)

private theorem path_bound {n H} (C : Centers n H) (l : List Nat) (h : Nat)
    (verts : ∀ z∈h::l,z∈intended C.v n) (ok : Valid (labels C.v n) h l) :
    |potential C h-potential C (endpoint h l)|≤(Walk.length h l:ℤ) := by
  induction l generalizing h with
  | nil => simp [endpoint,Walk.length]
  | cons k l ih =>
    have step := step_bound C (verts h (by simp)) (verts k (by simp)) (ok _ (by simp [emissions]))
    have tail := ih k (fun z hz => verts z (List.mem_cons_of_mem _ hz)) (fun a ha => ok a (by simp [emissions,ha]))
    have tri := abs_sub_le (potential C h) (potential C k) (potential C (endpoint k l))
    simp only [endpoint,Walk.length,Nat.cast_add]
    omega

theorem cost_via {n H} (C : Centers n H) (l : List Nat) (h z : Nat) (visit : z∈h::l)
    (verts : ∀ v∈h::l,v∈intended C.v n) (ok : Valid (labels C.v n) h l) :
    potential C h + potential C (endpoint h l) - 2*potential C z ≤ (Walk.length h l:ℤ) := by
  induction l generalizing h with
  | nil => obtain rfl := List.mem_singleton.mp visit; simp [endpoint,Walk.length] <;> omega
  | cons k l ih =>
    rcases List.mem_cons.mp visit with eq | rest
    · subst z
      have path := (abs_le.mp (path_bound C (k::l) h verts ok)).1
      omega
    · have step := (abs_le.mp (step_bound C (verts h (by simp)) (verts k (by simp)) (ok _ (by simp [emissions])))).2
      have tail := ih k rest (fun v hv => verts v (List.mem_cons_of_mem _ hv)) (fun a ha => ok a (by simp [emissions,ha]))
      simp only [Walk.length,endpoint,Nat.cast_add]
      omega

theorem even_lower {n H} (C : Centers n H) (hn : 0 < n) :
    let E := augmentedSpectrum (labels C.v n) (C.v n)
    let real : Realizable E := (grid_entry C hn).1
    2+C.v n+3*GridBands.length C.v n ≤ minimumDegree E real+16*n := by
  let A := labels C.v n
  let E := augmentedSpectrum A (C.v n)
  obtain ⟨real,forced,internalLabels,componentEq⟩ := grid_entry C hn
  obtain ⟨w,l,viable,close,reachable,valid,supp,budget⟩ := minimum_entry_trace real (Finset.mem_insert_self ..)
  obtain rfl : w=C.v n := (forced w).mp viable
  have vertices (z) (hz : z∈C.v n::l) : z∈intended C.v n :=
    (componentEq z).mp (same_component.mp (reachable z hz))
  have cl : Valid A (C.v n) l := fun a ha => (internalLabels a).mp (valid a ha)
  have outer : C.v n+4∈group C.v n := mem_group.mpr (Or.inr (Or.inr rfl))
  have lab : 2*(C.v n+4)∈A := mem_labels.mpr (Or.inr (Or.inl
    ⟨_,mem_intended.mpr ⟨n,Nat.le_refl _,outer⟩,rfl⟩))
  have actual : 2+2*(C.v n+4)∈E := (mem_augmented ..).mpr (Or.inr (Or.inr ⟨_,lab,rfl⟩))
  obtain ⟨s,hs,eq⟩ : ∃ s∈emissions 0 (C.v n) l, 2+s=2+2*(C.v n+4) := by
    rcases (supp _).mp actual with z | w | witness <;> first | omega | exact witness
  obtain ⟨x,hx,y,hy,xy⟩ := emission_representation _ _ hs
  have matchX := (outer_witness C (Nat.le_refl n) (vertices _ hx) (vertices _ hy) (by omega)).1
  have travel := cost_via C l (C.v n) (C.v n+4) (matchX ▸ hx) vertices cl
  have root : 0∈group C.v 0 := mem_group.mpr (Or.inr (Or.inl C.origin.symm))
  have p0 : potential C 0=0 := by simp [at_group C (Nat.zero_le _) root,C.origin,GridBands.length]
  have pout : potential C (C.v n+4)=8*(n:ℤ)-(GridBands.length C.v n:ℤ) := by
    rw [at_group C (Nat.le_refl n) outer,if_neg (by omega)]
  rw [close,p0,center_potential C (Nat.le_refl n),pout] at travel
  change 2+C.v n+3*GridBands.length C.v n ≤ minimumDegree (augmentedSpectrum (labels C.v n) (C.v n)) real+16*n
  omega

theorem cap {n H} (C : Centers n H) {s : Nat} (hs : s∈augmentedSpectrum (labels C.v n) (C.v n)) :
    s ≤ 1408*H+10 := by
  rcases (mem_augmented ..).mp hs with z | u | ⟨a,ha,eq⟩
  · omega
  · have := C.bands n (Nat.le_refl _); omega
  · have := label_band C ha; omega

end
end HiddenDegree.LadderTravel
