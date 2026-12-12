import HiddenDegree.RoutingUpper
import HiddenDegree.PolynomialConsequences

/-! Translation of the positive component of an even spectrum. -/
namespace HiddenDegree.EvenShadow
open MidpointGraphs Walk PolynomialBounds PolynomialFibers PolynomialConsequences Routing
open scoped Classical
noncomputable section

def translated (E : Finset Nat) : List Nat := ((E.filter (2≤·)).image (·-2)).toList

theorem mem_translated {E : Finset Nat} {a : Nat} : a ∈ translated E ↔ 2+a∈E := by
  simp only [translated,Finset.mem_toList,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨n,⟨hn,lo⟩,rfl⟩
    rwa [show 2+(n-2)=n by omega]
  · intro h
    exact ⟨2+a,⟨h,by omega⟩,by omega⟩

/-- All translated counts that the component containing the terminal height
can emit internally, including all its doubled vertices. -/
def internal (E : Finset Nat) : List Nat := (translated E).filter (fun a =>
  decide (∃ x y, Reaches (translated E) 0 x ∧ Reaches (translated E) 0 y ∧ x+y=a))

theorem mem_internal {E : Finset Nat} {a : Nat} : a∈internal E ↔ a∈translated E ∧
    ∃ x y, Reaches (translated E) 0 x ∧ Reaches (translated E) 0 y ∧ x+y=a := by simp [internal]

private theorem doubled {E : Finset Nat} {x : Nat} (h : Reaches (translated E) 0 x) :
    2*x∈internal E := mem_internal.mpr ⟨h.formal,x,x,h,h,by omega⟩

theorem same_component {E : Finset Nat} {x : Nat} : Reaches (internal E) 0 x ↔ Reaches (translated E) 0 x := by
  refine ⟨fun h => h.mono (fun _ ha => (mem_internal.mp ha).1),?_⟩
  intro h
  induction h with
  | refl hf => exact .refl (doubled (.refl hf))
  | @step x y path hy ne sum ih =>
    have ry := Reaches.step path hy ne sum
    exact .step ih (doubled ry) ne (mem_internal.mpr ⟨sum,x,y,path,ry,rfl⟩)

theorem shadow_realizable {E : Finset Nat} (two : 2∈E) : OddWalkRealizable (internal E) := by
  apply (root_component_criterion _).mpr
  have zero : Reaches (translated E) 0 0 := .refl (mem_translated.mpr (by simpa using two))
  refine ⟨doubled zero,?_⟩
  intro n hn
  obtain ⟨x,y,hx,hy,eq⟩ := (mem_internal.mp hn).2
  exact ⟨x,y,same_component.mpr hx,same_component.mpr hy,eq⟩

def spectrumOf (E : Finset Nat) := actualOddLabels (internal E)

def augmentedSpectrum (A : List Nat) (u : Nat) : Finset Nat :=
  insert 0 (insert (1+u) ((actualOddLabels A).image (1+·)))

def Viable (E : Finset Nat) (u : Nat) : Prop :=
  ∃ ls, EvenAdmissible ((u+1)::ls) ∧ (emissions 0 0 ((u+1)::ls)).toFinset = E

private def enter (u : Nat) (l : List Nat) := (u+1) :: l.map Nat.succ

private theorem enter_adm (u : Nat) (l : List Nat) :
    EvenAdmissible (enter u l) ↔ endpoint u l=0 := by
  change (endpoint (u+1) (l.map Nat.succ) = 1 ∧ _) ↔ _
  rw [endpoint_succ]
  constructor
  · intro h; omega
  · intro h
    refine ⟨by omega,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      omega

private theorem enter_cost (u : Nat) (l : List Nat) :
    length 0 (enter u l) = 1+u + length u l := by
  simp [enter,length,length_succ,distance,Nat.add_comm]

private theorem enter_emits (u : Nat) (l : List Nat) (n : Nat) :
    n ∈ emissions 0 0 (enter u l) ↔ n=0 ∨ n=u+1 ∨ ∃ a∈emissions 0 u l, 2+a=n := by
  simp only [enter,emissions,Nat.zero_add,Nat.mul_zero,List.mem_cons]
  rw [emissions_succ,emissions_shift 1]
  simp only [List.mem_map]
  grind

private theorem from_even {ks : List Nat} (adm : EvenAdmissible ks) :
    ∃ u l, ks=enter u l ∧ endpoint u l=0 := by
  cases ks with
  | nil => simp [EvenAdmissible,endpoint] at adm
  | cons k ks =>
    have kp := adm.2 k List.mem_cons_self
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have eq : (ks.map Nat.pred).map Nat.succ = ks := by
      rw [List.map_map]
      calc _ = ks.map id := List.map_congr_left (fun a ha => Nat.succ_pred_eq_of_pos
                 (adm.2 a (List.mem_cons_of_mem _ ha)))
           _ = _ := List.map_id _
    have e : (u+1) :: ks = enter u (ks.map Nat.pred) := congrArg ((u+1) :: ·) eq.symm
    exact ⟨u,_,e,(enter_adm ..).mp (e ▸ adm)⟩

private theorem reaches_terminal {B : List Nat} (h : Nat) (l : List Nat) (ok : Valid B h l) :
    ∀ z∈h::l, Reaches B (endpoint h l) z := by
  induction l generalizing h with
  | nil => intro z hz; obtain rfl := List.mem_singleton.mp hz; exact .refl (ok _ (by simp [endpoint,emissions]))
  | cons k l ih =>
    have tail := ih k (fun n hn => ok n (by simp [emissions,hn]))
    intro z hz
    rcases List.mem_cons.mp hz with he | hz
    · subst z
      by_cases eq : k=h
      · exact eq ▸ tail k List.mem_cons_self
      · exact .step (tail k List.mem_cons_self) (ok _ (by simp [emissions])) eq
          (by simpa [Nat.add_comm] using ok (h+k) (by simp [emissions]))
    · exact tail _ hz

private theorem interior_data {E : Finset Nat} {u : Nat} {l : List Nat}
    (close : endpoint u l=0) (eq : (emissions 0 0 (enter u l)).toFinset = E) :
    (∀ z∈u::l, Reaches (internal E) 0 z) ∧ Valid (internal E) u l := by
  have ok : Valid (translated E) u l := fun a ha => mem_translated.mpr (eq ▸
    List.mem_toFinset.mpr ((enter_emits ..).mpr (Or.inr (Or.inr ⟨a,ha,rfl⟩))))
  have reach := reaches_terminal u l ok
  rw [close] at reach
  refine ⟨fun z hz => same_component.mpr (reach z hz),?_⟩
  intro n hn
  obtain ⟨x,hx,y,hy,es⟩ := emission_representation u l hn
  exact mem_internal.mpr ⟨ok n hn,x,y,reach x hx,reach y hy,es⟩

private theorem unpack {E : Finset Nat} {u : Nat} (v : Viable E u) :
    ∃ l, endpoint u l=0 ∧ (emissions 0 0 (enter u l)).toFinset=E := by
  obtain ⟨ls,adm,eq⟩ := v
  obtain ⟨w,l,id,close⟩ := from_even adm
  obtain ⟨head,_⟩ := List.cons.inj id
  have uw : u=w := by omega
  exact ⟨l,uw ▸ close,uw ▸ id ▸ eq⟩

theorem entry_data {E : Finset Nat} {u : Nat} (v : Viable E u) :
    2∈E ∧ Reaches (internal E) 0 u ∧
      E = insert 0 (insert (1+u) ((spectrumOf E).image (1+·))) := by
  obtain ⟨l,close,eq⟩ := unpack v
  obtain ⟨reach,ok⟩ := interior_data close eq
  have ru := reach u List.mem_cons_self
  have hs : ∀ {x y B}, Reaches B x y → 2*x∈B := by
    intro x y B h
    induction h with
    | refl h => exact h
    | step _ _ _ _ ih => exact ih
  have two := mem_translated.mp (hs (same_component.mp ru))
  refine ⟨by simpa using two,ru,?_⟩
  ext n
  have mem : n∈E ↔ n=0 ∨ n=u+1 ∨ ∃ a∈emissions 0 u l, 2+a=n := by
    rw [← eq,List.mem_toFinset,enter_emits]
  simp only [spectrumOf,actualOddLabels,Finset.mem_insert,Finset.mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · intro hn
    rcases mem.mp hn with h | h | ⟨a,ha,es⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr ⟨1+a,⟨a,ok _ ha,rfl⟩,by omega⟩)
  · rintro (h | h | ⟨_,⟨a,ha,rfl⟩,rfl⟩)
    · exact mem.mpr (Or.inl h)
    · exact mem.mpr (Or.inr (Or.inl (by omega)))
    · have := mem_translated.mp (mem_internal.mp ha).1
      simpa [← Nat.add_assoc] using this

def pathDistance {X : Finset Nat} (G : SimpleGraph X) (x y : X) : Nat :=
  sInf {d | ∃ p : G.Walk x y, p.IsPath ∧ pathWeight p=d}

private theorem weight_edges {X : Finset Nat} {G : SimpleGraph X} {x y : X} (p : G.Walk x y) :
    pathWeight p = ((p.edges : Multiset (Sym2 X)).map edgeWeight).sum := by
  induction p with
  | nil => rfl
  | cons adj p ih => simp [pathWeight,ih,edgeWeight]

theorem distance_attained {X : Finset Nat} {G : SimpleGraph X} (conn : G.Connected) (x y : X) :
    ∃ p : G.Walk x y, p.IsPath ∧ pathWeight p=pathDistance G x y := by
  obtain ⟨p,hp⟩ := conn.exists_isPath x y
  exact Nat.sInf_mem (s := {d | ∃ p : G.Walk x y, p.IsPath ∧ pathWeight p=d}) ⟨_,p,hp,rfl⟩

theorem distance_le_tree {X : Finset Nat} {G : SimpleGraph X} (conn : G.Connected) (x y : X) :
    pathDistance G x y ≤ mst G := by
  classical
  obtain ⟨T,sub,tree,weight⟩ := mst_attained conn
  obtain ⟨p,hp⟩ := tree.isConnected.exists_isPath x y
  have b : pathDistance G x y ≤ pathWeight (p.mapLe sub) := Nat.sInf_le ⟨_,hp.mapLe sub,rfl⟩
  let used : Finset (Sym2 X) := ⟨p.edges,hp.isTrail.edges_nodup⟩
  have inc : used ⊆ T.edgeFinset := fun e he => SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have bound : (∑ e∈used,edgeWeight e) ≤ graphWeight T := Finset.sum_le_sum_of_subset inc
  apply b.trans
  rw [← weight,weight_edges]
  simpa [SimpleGraph.Walk.mapLe,SimpleGraph.Walk.edges_map,SimpleGraph.Hom.coe_ofLE] using bound

private theorem length_append (h : Nat) (l k : List Nat) :
    length h (l++k)= length h l + length (endpoint h l) k := by
  induction l generalizing h with
  | nil => simp [length,endpoint]
  | cons x xs ih => simp [length,endpoint,ih,Nat.add_assoc]

private theorem valid_path {A : List Nat} {x y : vertices A} (p : (reachableGraph A).Walk x y) :
    Valid A x.val (tailHeights p) := by
  intro n hn
  rcases (emissions_iff p n).mp hn with ⟨z,_,rfl⟩ | ⟨e,he,rfl⟩
  · exact (mem_vertices.mp z.property).formal
  · have h := p.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ a b => exact (show (reachableGraph A).Adj a b from h).2

private theorem enter_support {u : Nat} {A l : List Nat} (emits : ∀ a, a∈emissions 0 u l ↔ a∈A) :
    (emissions 0 0 (enter u l)).toFinset = augmentedSpectrum A u := by
  ext n
  rw [List.mem_toFinset,enter_emits]
  simp only [augmentedSpectrum,actualOddLabels,Finset.mem_insert,Finset.mem_image,List.mem_toFinset,List.mem_map]
  simp_rw [emits]
  grind

theorem augment_accessible {A : List Nat} {u : Nat} (ha : OddWalkRealizable A) (ru : Reaches A 0 u) :
    Viable (augmentedSpectrum A u) u ∧ Realizable (augmentedSpectrum A u) := by
  have zero := ((root_component_criterion A).mp ha).1
  let root : vertices A := ⟨0,mem_vertices.mpr (.refl (by simpa using zero))⟩
  let start : vertices A := ⟨u,mem_vertices.mpr ru⟩
  obtain ⟨p⟩ := reachable_connected zero start root
  obtain ⟨ks,closed,supp⟩ := ha
  let l := tailHeights p ++ ks
  have last : endpoint u (tailHeights p)=0 := end_heights p
  have adm : EvenAdmissible (enter u l) := (enter_adm ..).mpr (by simpa [l,endpoint_append,last] using closed)
  have eq := enter_support (u := u) (l := l) (A := A) (by
    intro n
    rw [mem_emissions_append,last,supp]
    exact ⟨fun h => h.elim (valid_path p _) id,Or.inr⟩)
  obtain ⟨q,_,spec⟩ := WalkRealization.walk_to_polynomial true (enter u l) adm
  exact ⟨⟨l.map Nat.succ,adm,eq⟩,q,spec.trans eq⟩

theorem viable_iff {E : Finset Nat} {u : Nat} : Viable E u ↔
    2∈E ∧ Reaches (internal E) 0 u ∧ E=augmentedSpectrum (internal E) u := by
  refine ⟨entry_data,?_⟩
  rintro ⟨two,ru,eq⟩
  have h := (augment_accessible (shadow_realizable two) ru).1
  exact eq.symm ▸ h

def entryDistance {E : Finset Nat} {u : Nat} (v : Viable E u) : Nat :=
  let ru := (entry_data v).2.1
  let h0 := ((root_component_criterion _).mp (shadow_realizable (entry_data v).1)).1
  pathDistance (reachableGraph (internal E))
    ⟨0,mem_vertices.mpr (.refl (by simpa using h0))⟩ ⟨u,mem_vertices.mpr ru⟩

theorem entryDistance_le_tree {E : Finset Nat} {u : Nat} (v : Viable E u) :
    entryDistance v ≤ mst (reachableGraph (internal E)) :=
  distance_le_tree (reachable_connected (((root_component_criterion _).mp
    (shadow_realizable (entry_data v).1)).1)) _ _

def originalDistance {A : List Nat} {u : Nat} (hA : OddWalkRealizable A) (ru : Reaches A 0 u) : Nat :=
  pathDistance (reachableGraph A)
    ⟨0,mem_vertices.mpr (.refl (by simpa using ((root_component_criterion _).mp hA).1))⟩
    ⟨u,mem_vertices.mpr ru⟩

theorem augmented_degree_upper {A : List Nat} {u : Nat} (hA : OddWalkRealizable A) (ru : Reaches A 0 u) :
    minimumDegree (augmentedSpectrum A u) (augment_accessible hA ru).2 ≤
      minimumDegree (actualOddLabels A) (odd_spectrum_realizable hA) + 1+u+originalDistance hA ru := by
  have zero := ((root_component_criterion _).mp hA).1
  let root : vertices A := ⟨0,mem_vertices.mpr (.refl (by simpa using zero))⟩
  let start : vertices A := ⟨u,mem_vertices.mpr ru⟩
  obtain ⟨p,_,cost⟩ := distance_attained (reachable_connected zero) root start
  let l := tailHeights p.reverse
  have last : endpoint u l=0 := end_heights p.reverse
  have travel : length u l=originalDistance hA ru := by
    change length start.val _ = pathDistance _ root start
    rw [lengths,← cost, weight_edges,SimpleGraph.Walk.edges_reverse]
    simp
  obtain ⟨ks,adm,deg,supp⟩ := CollapseComparison.minimum_attained hA
  let t := l++ks
  have done : endpoint u t=0 := by simpa [t,endpoint_append,last] using adm
  have emits (a) : a∈emissions 0 u t ↔ a∈A := by
    rw [mem_emissions_append,last,supp]
    exact ⟨fun h => h.elim (valid_path p.reverse _) id,Or.inr⟩
  have eq := enter_support emits
  obtain ⟨q,qd,qs⟩ := WalkRealization.walk_to_polynomial true (enter u t) ((enter_adm ..).mpr done)
  have upper := minimumDegree_le (augment_accessible hA ru).2 q (qs.trans eq)
  rw [qd,enter_cost,length_append,last,travel] at upper
  change minimumDegree _ _ ≤ minimumDegree (actualOddLabels A) _ + 1+u+originalDistance hA ru
  rw [odd_minimum_degree hA]
  omega

theorem entry_degree_upper {E : Finset Nat} (real : Realizable E) {u : Nat} (v : Viable E u) :
    minimumDegree E real ≤
      minimumDegree (spectrumOf E) (odd_spectrum_realizable (shadow_realizable (entry_data v).1)) +
        1+u+entryDistance v := by
  obtain ⟨two,ru,eq⟩ := entry_data v
  have upper := augmented_degree_upper (shadow_realizable two) ru
  have same {S T : Finset Nat} (he : S=T) (hs : Realizable S) (ht : Realizable T) :
      minimumDegree S hs = minimumDegree T ht := by subst T; rfl
  rw [same eq real (augment_accessible (shadow_realizable two) ru).2]
  exact upper

theorem same_internal_edges {E : Finset Nat} {x y : Nat} (hx : Reaches (translated E) 0 x)
    (hy : Reaches (translated E) 0 y) : x+y ∈ internal E ↔ x+y ∈ translated E :=
  ⟨fun h => (mem_internal.mp h).1,fun h => mem_internal.mpr ⟨h,x,y,hx,hy,rfl⟩⟩

def radius (E : Finset Nat) := (vertices (internal E)).sup id

private theorem height_le {E : Finset Nat} {x : Nat} (h : Reaches (internal E) 0 x) :
    x ≤ radius E := Finset.le_sup (f := id) (mem_vertices.mpr h)

private theorem witness_le_radius {E : Finset Nat} (two : 2∈E) {a : Nat} (ha : a ∈ internal E) :
    witnessCost (internal E) a ≤ radius E := by
  obtain ⟨x,y,hx,hy,_,d⟩ := witnessCost_attained (shadow_realizable two) ha
  have := height_le hx
  have := height_le hy
  unfold distance at d
  omega

/-- Only the entry emission can replace an obligation missing from the
translated internal walk. -/
theorem omitted_at_entry {E : Finset Nat} {u : Nat} {l : List Nat}
    (eq : (emissions 0 0 (enter u l)).toFinset = E) {a : Nat} (ha : a∈internal E)
    (missing : a∉emissions 0 u l) : 2+a=1+u := by
  have hm := mem_translated.mp (mem_internal.mp ha).1
  rw [← eq,List.mem_toFinset,enter_emits] at hm
  rcases hm with h | h | ⟨b,hb,sum⟩
  · omega
  · omega
  · exact False.elim (missing ((show b=a by omega) ▸ hb))

private theorem even_witness_lower {E : Finset Nat} {u : Nat} {l : List Nat}
    (close : endpoint u l=0) (eq : (emissions 0 0 (enter u l)).toFinset = E) :
    independentWitnessCost (internal E) ≤ length u l + radius E := by
  classical
  let A := internal E
  let w := witnessCost A
  let K := A.toFinset.erase (u-1)
  have viable : Viable E u := ⟨l.map Nat.succ,(enter_adm ..).mpr close,eq⟩
  have reach := (interior_data close eq).1
  have core : bill w K.toList ≤ length u l := by
    rw [← bill_positive]
    apply cover_lower_bound (tag := Nat.add) w u l _ (K.nodup_toList.filter _)
    · intro a ha
      obtain ⟨h,hp⟩ := List.mem_filter.mp ha
      obtain ⟨ne,ha⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp h)
      have hit : a∈emissions 0 u l := by
        by_contra miss
        have := omitted_at_entry eq (List.mem_toFinset.mp ha) miss
        omega
      exact tags_of_emission u l hit (by
        intro x hx eq
        have z := witnessCost_double (reach x hx)
        change witnessCost A (2*x) = 0 at z
        have pos : 0 < witnessCost A a := of_decide_eq_true hp
        rw [eq] at z
        omega) (fun _ _ _ _ e => e)
    · intro x y step
      obtain ⟨hx,hy,_⟩ := step_data u l step
      exact witnessCost_le (reach x hx) (reach y hy)
  rw [bill,Finset.sum_map_toList] at core
  change independentWitnessCost A ≤ _
  rw [independentWitnessCost,bill,Finset.sum_map_toList]
  by_cases h : u-1∈A.toFinset
  · have add := Finset.sum_erase_add A.toFinset w h
    have extra := witness_le_radius (entry_data viable).1 (List.mem_toFinset.mp h)
    change (∑ x ∈ K,w x) + w (u-1) = ∑ x∈A.toFinset,w x at add
    change w (u-1) ≤ _ at extra
    change (∑ x∈A.toFinset,w x) ≤ _
    exact add.symm.le.trans (Nat.add_le_add core extra)
  · have k : K = A.toFinset := Finset.erase_eq_of_notMem h
    rw [k] at core
    exact core.trans (Nat.le_add_right _ _)

theorem exists_viable {E : Finset Nat} (real : Realizable E) (zero : 0∈E) : ∃ u, Viable E u := by
  obtain ⟨ks,adm,support,_⟩ := PolynomialSweep.minimumDegree_walk real
  simp only [if_pos zero] at adm support
  obtain ⟨u,l,rfl,close⟩ := from_even adm
  exact ⟨u,l.map Nat.succ,adm,Finset.ext (fun n => List.mem_toFinset.trans (support n))⟩

/-- An optimal polynomial supplies a normalized interior trace and the entire
degree budget, including its initial step. -/
theorem minimum_entry_trace {E : Finset Nat} (real : Realizable E) (zero : 0∈E) :
    ∃ u l, Viable E u ∧ endpoint u l=0 ∧ (∀ z∈u::l, Reaches (internal E) 0 z) ∧
      Valid (internal E) u l ∧
      (∀ a, a∈E ↔ a=0 ∨ a=u+1 ∨ ∃ s∈emissions 0 u l,2+s=a) ∧
      2+u+length u l ≤ minimumDegree E real := by
  obtain ⟨ks,adm,supp,budget⟩ := PolynomialSweep.minimumDegree_walk real
  simp only [if_pos zero] at adm supp
  obtain ⟨u,l,rfl,close⟩ := from_even adm
  have eq := Finset.ext (fun n => List.mem_toFinset.trans (supp n))
  obtain ⟨reach,valid⟩ := interior_data close eq
  rw [enter_cost] at budget
  exact ⟨u,l,⟨l.map Nat.succ,adm,eq⟩,close,reach,valid,
    fun a => (supp a).symm.trans (enter_emits u l a),by omega⟩

/-- Explicit constants in the uniform estimate d(E) = W(A) + O(r+T+1). -/
theorem uniform_shadow_bounds {E : Finset Nat} (real : Realizable E) (zero : 0∈E) :
    let A := internal E
    independentWitnessCost A ≤ minimumDegree E real + radius E ∧
    minimumDegree E real ≤ independentWitnessCost A + radius E + 3*mst (reachableGraph A) + 2 := by
  obtain ⟨ks,adm,support,budget⟩ := PolynomialSweep.minimumDegree_walk real
  simp only [if_pos zero] at adm support
  obtain ⟨u,l,rfl,close⟩ := from_even adm
  have eq := Finset.ext (fun n => List.mem_toFinset.trans (support n))
  have v : Viable E u := ⟨l.map Nat.succ,adm,eq⟩
  have low := even_witness_lower close eq
  rw [enter_cost] at budget
  have uBound := height_le (entry_data v).2.1
  have dBound := entryDistance_le_tree v
  have up := entry_degree_upper real v
  let A := internal E
  have hA := shadow_realizable (entry_data v).1
  obtain ⟨route,closed,labels,b⟩ := covering_tour A hA
  have hfeas : 1+length 0 route ∈ CollapseComparison.walkCosts A := ⟨route,closed,rfl,labels⟩
  have best := Nat.sInf_le hfeas
  change CollapseComparison.minimum A hA ≤ 1+length 0 route at best
  change minimumDegree E real ≤ minimumDegree (actualOddLabels A) _ + 1 + u + _ at up
  rw [odd_minimum_degree hA] at up
  change minimumDegree E real ≤ CollapseComparison.minimum A hA + 1+u+entryDistance v at up
  change mst (reachableGraph A) ≥ _ at dBound
  change independentWitnessCost A ≤ _ at low
  change independentWitnessCost A ≤ _ ∧ _ ≤ independentWitnessCost A + radius E + 3*mst (reachableGraph A)+2
  omega

/-- Every spectrum of cap M has an odd comparison spectrum within the same
cap, with a uniform subquadratic loss. This transfers any quadratic upper
coefficient proved for odd spectra to the full family. -/
theorem odd_comparison_uniform (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ M : Nat in Filter.atTop, ∀ (E : Finset Nat) (hE : Realizable E), (∀ n∈E,n≤M) →
      ∃ (S : Finset Nat) (hS : Realizable S), 0∉S ∧ (∀ n∈S,n≤M) ∧
        (minimumDegree E hE : ℝ) ≤ (minimumDegree S hS : ℝ)+ε*(M : ℝ)^2 := by
  obtain ⟨K,hK⟩ := exists_nat_ge (4/ε)
  filter_upwards [Filter.eventually_ge_atTop (max K 1),
    reachable_tree_uniform_subquadratic (ε/2) (by positivity)] with M large small
  intro E hE cap
  by_cases zero : 0∈E
  · obtain ⟨u,v⟩ := exists_viable hE zero
    obtain ⟨two,ru,eq⟩ := entry_data v
    let A := internal E
    have ha := shadow_realizable two
    have capA (a) (hm : a∈A) : 2+a≤M := cap _ (mem_translated.mp (mem_internal.mp hm).1)
    have uc := capA _ ru.formal
    have tr := small A (((root_component_criterion A).mp ha).1)
      (fun a hm => by have := capA _ hm; omega)
    have dup := entry_degree_upper hE v
    have dt := entryDistance_le_tree v
    have nb : minimumDegree E hE ≤ minimumDegree (spectrumOf E) (odd_spectrum_realizable ha) +
        (1+u) + mst (reachableGraph A) := by
      change _ ≤ mst (reachableGraph A) at dt
      omega
    refine ⟨spectrumOf E,odd_spectrum_realizable ha,by simp [spectrumOf,actualOddLabels],?_,?_⟩
    · intro n hn
      obtain ⟨a,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
      have := capA a hm
      omega
    · have hM : (1:ℝ) ≤ M := by exact_mod_cast (le_trans (le_max_right K 1) large)
      have Kbound : (K:ℝ) ≤ M := by exact_mod_cast (le_trans (le_max_left K 1) large)
      have scale := (div_le_iff₀ positive).mp (hK.trans Kbound)
      have prod := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg M)
      have uR : (u:ℝ) ≤ M := by exact_mod_cast (show u≤M by omega)
      have nbR : (minimumDegree E hE : ℝ) ≤ (minimumDegree (spectrumOf E) (odd_spectrum_realizable ha) : ℝ) +
          (1+(u:ℝ)) + (mst (reachableGraph A) : ℝ) := by exact_mod_cast nb
      nlinarith
  · exact ⟨E,hE,zero,cap,by nlinarith [mul_nonneg positive.le (sq_nonneg (M : ℝ))]⟩

end
end HiddenDegree.EvenShadow
