import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.AddSub
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! A rooted Euler circuit with explicitly prescribed edge multiplicities. -/
namespace HiddenDegree.EulerMultiset
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

def incidence (E : Multiset (Sym2 V)) (x : V) : Nat :=
  (E.filter (fun e => x ∈ e)).card

private theorem incidence_add (E F : Multiset (Sym2 V)) (x : V) :
    incidence (E+F) x = incidence E x + incidence F x := by simp [incidence]

private theorem incidence_cons (E : Multiset (Sym2 V)) (x y z : V) :
    incidence (s(x,y) ::ₘ E) z = incidence E z + (if z=x ∨ z=y then 1 else 0) := by
  by_cases h : z=x ∨ z=y <;> simp [incidence,Sym2.mem_iff,h]

def boundary (E : Multiset (Sym2 V)) (u v : V) : Prop :=
  ∀ z, (incidence E z + (if z=u then 1 else 0) + (if z=v then 1 else 0)) % 2 = 0

private theorem toggle {E : Multiset (Sym2 V)} {x y v : V} (ne : x ≠ y) :
    boundary (s(x,y) ::ₘ E) x v ↔ boundary E y v := by
  constructor <;> intro h z <;> have hz := h z
  all_goals
    simp only [incidence_cons] at hz ⊢
    split_ifs at hz ⊢ <;> first | omega | grind

private theorem used_boundary {x y : V} (p : G.Walk x y) :
    boundary (p.edges : Multiset (Sym2 V)) x y := by
  induction p with
  | @nil a =>
    intro z
    by_cases hz : z=a <;> simp [incidence,hz]
  | cons adj p ih => exact (toggle adj.ne).mpr ih

private theorem remaining_boundary {E F : Multiset (Sym2 V)} {x y : V}
    (h : boundary (E+F) x x) (hp : boundary E x y) : boundary F y x := by
  intro z
  have hh := h z
  have pp := hp z
  rw [incidence_add] at hh
  split_ifs at * <;> omega

/-- A residual multiset with boundary u,v contains a walk from u to v. -/
private theorem join_endpoints (E : Multiset (Sym2 V)) (allowed : ∀ e ∈ E, e ∈ G.edgeSet)
    (u v : V) (bal : boundary E u v) :
    ∃ p : G.Walk u v, (p.edges : Multiset (Sym2 V)) ≤ E := by
  classical
  by_cases eq : u=v
  · subst v
    exact ⟨.nil,Multiset.zero_le _⟩
  have h := bal u
  simp [eq] at h
  have pos : 0 < (E.filter (fun e => u ∈ e)).card := by change 0 < incidence E u; omega
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp pos
  obtain ⟨he,ue⟩ := Multiset.mem_filter.mp he
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp ue
  have adj : G.Adj u y := allowed _ he
  let F := E.erase s(u,y)
  have eqF : s(u,y) ::ₘ F = E := Multiset.cons_erase he
  have next : boundary F y v := (toggle adj.ne).mp (eqF ▸ bal)
  obtain ⟨p,hp⟩ := join_endpoints F (fun e h => allowed e (Multiset.mem_of_mem_erase h)) y v next
  refine ⟨.cons adj p,?_⟩
  rw [← eqF]
  exact Multiset.cons_le_cons _ hp
termination_by E.card
decreasing_by
  rw [Multiset.card_erase_of_mem he]
  exact Nat.sub_lt (Multiset.card_pos_iff_exists_mem.mpr ⟨_,he⟩) (by decide : 0 < 1)

/-- The walk using a fixed edge and returning along unused copies. -/
private theorem circuit_through {E : Multiset (Sym2 V)} (allowed : ∀ e ∈ E, e ∈ G.edgeSet)
    {root x y : V} (bal : boundary E root root) (he : s(x,y) ∈ E) :
    ∃ p : G.Walk x x, (p.edges : Multiset (Sym2 V)) ≤ E ∧ 0 < p.length := by
  classical
  have adj : G.Adj x y := allowed _ he
  let F := E.erase s(x,y)
  have eF : s(x,y) ::ₘ F = E := Multiset.cons_erase he
  have atx : boundary E x x := by
    intro z
    have h := bal z
    split_ifs at * <;> omega
  have next := (toggle adj.ne).mp (eF ▸ atx)
  obtain ⟨p,hp⟩ := join_endpoints F (fun _ h => allowed _ (Multiset.mem_of_mem_erase h)) y x next
  exact ⟨.cons adj p,eF ▸ Multiset.cons_le_cons _ hp,by simp⟩

private theorem splice {root x : V} (p : G.Walk root root) (hx : x ∈ p.support)
    (q : G.Walk x x) : ∃ t : G.Walk root root,
      (t.edges : Multiset (Sym2 V)) = (p.edges : Multiset _) + (q.edges : Multiset _) := by
  classical
  let left := p.takeUntil x hx
  let right := p.dropUntil x hx
  have h : left.append right = p := p.take_spec hx
  refine ⟨left.append (q.append right),?_⟩
  conv_rhs => rw [← h]
  simp only [SimpleGraph.Walk.edges_append,← Multiset.coe_add]
  ac_rfl

/-- A finite multiset of allowed undirected edges has a circuit with exactly
those multiplicities when it has even incidence and spans a connected graph. -/
theorem circuit {root : V} (E : Multiset (Sym2 V)) (allowed : ∀ e ∈ E, e ∈ G.edgeSet)
    (bal : boundary E root root)
    (spans : ∀ z, (SimpleGraph.fromEdgeSet {e | e ∈ E}).Reachable root z) :
    ∃ p : G.Walk root root, (p.edges : Multiset (Sym2 V)) = E := by
  classical
  let possible := (Finset.range (E.card+1)).filter (fun n =>
    ∃ p : G.Walk root root, (p.edges : Multiset (Sym2 V)) ≤ E ∧ p.length = n)
  have mem {p : G.Walk root root} (hp : (p.edges : Multiset _) ≤ E) :
      p.length ∈ possible := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,p,hp,rfl⟩
    have b := Multiset.card_le_card hp
    simpa using Nat.lt_succ_of_le b
  have ne : possible.Nonempty := ⟨0,mem (p := .nil) (Multiset.zero_le _)⟩
  obtain ⟨p,hp,plen⟩ := (Finset.mem_filter.mp (possible.max'_mem ne)).2
  obtain ⟨F,hF⟩ := exists_add_of_le hp
  refine ⟨p,?_⟩
  by_contra diff
  have nz : F ≠ 0 := fun eq => diff (by simpa [eq] using hF.symm)
  have res : boundary F root root := remaining_boundary (hF ▸ bal) (used_boundary p)
  have allowF (e) (he : e ∈ F) : e ∈ G.edgeSet :=
    allowed _ (hF ▸ Multiset.mem_add.mpr (Or.inr he))
  have hit : ∃ x y, x ∈ p.support ∧ s(x,y) ∈ F := by
    by_contra! miss
    have all (z) : z ∈ p.support := by
      have walk := ((SimpleGraph.fromEdgeSet {e | e ∈ E}).reachable_iff_reflTransGen root z).mp (spans z)
      induction walk with
      | refl => exact p.start_mem_support
      | @tail x y _ adj hx =>
        have xy : s(x,y) ∈ E := adj.1
        rw [hF,Multiset.mem_add] at xy
        rcases xy with he | he
        · exact p.snd_mem_support_of_mem_edges he
        · exact (miss x y hx he).elim
    obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr nz)
    induction e using Sym2.ind with
    | _ a b => exact miss a b (all a) he
  obtain ⟨x,y,hx,hxy⟩ := hit
  obtain ⟨q,hq,pos⟩ := circuit_through allowF res hxy
  obtain ⟨t,eq⟩ := splice p hx q
  have ht : (t.edges : Multiset _) ≤ E := by rw [eq,hF]; exact add_le_add_left hq _
  have max := possible.le_max' _ (mem ht)
  have sz := congrArg Multiset.card eq
  simp at sz
  omega

private theorem match_boundary {T : SimpleGraph V} (conn : T.Connected)
    (B : Multiset (Sym2 V)) (loopfree : ∀ e ∈ B, ¬e.IsDiag) :
    ∃ Q : Multiset (Sym2 V), (∀ e ∈ Q, e ∈ T.edgeSet) ∧
      ∀ z, incidence Q z % 2 = incidence B z % 2 := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0,by simp,fun _ => rfl⟩
  | cons e B ih =>
    obtain ⟨Q,hQ,modQ⟩ := ih (fun x hx => loopfree _ (Multiset.mem_cons_of_mem hx))
    induction e using Sym2.ind with
    | _ a b =>
      have ne : a ≠ b := loopfree _ (Multiset.mem_cons_self _ _)
      obtain ⟨p⟩ := conn a b
      refine ⟨(p.edges : Multiset _) + Q,?_,?_⟩
      · intro x hx
        rcases Multiset.mem_add.mp hx with mem | mem
        · exact p.edges_subset_edgeSet mem
        · exact hQ _ mem
      · intro z
        have h := used_boundary p z
        have m := modQ z
        rw [incidence_add,incidence_cons]
        split_ifs at h ⊢ <;> first | omega | grind

private theorem reduce_pairs (Q : Multiset (Sym2 V)) :
    ∃ F : Finset (Sym2 V), (∀ e ∈ F, e ∈ Q) ∧
      ∀ z, incidence F.val z % 2 = incidence Q z % 2 := by
  classical
  induction Q using Multiset.induction_on with
  | empty => exact ⟨∅,by simp,fun _ => rfl⟩
  | cons e Q ih =>
    obtain ⟨F,sub,modF⟩ := ih
    induction e using Sym2.ind with
    | _ a b =>
      by_cases he : s(a,b) ∈ F
      · refine ⟨F.erase s(a,b),fun x hx => Multiset.mem_cons_of_mem (sub _ (Finset.mem_of_mem_erase hx)),?_⟩
        intro z
        have eq : s(a,b) ::ₘ (F.erase s(a,b)).val = F.val := Multiset.cons_erase he
        have m := modF z
        rw [← eq,incidence_cons] at m
        rw [incidence_cons]
        split_ifs at * <;> omega
      · refine ⟨insert s(a,b) F,?_,?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | h
          · exact Multiset.mem_cons_self _ _
          · exact Multiset.mem_cons_of_mem (sub _ h)
        · intro z
          have := modF z
          rw [Finset.insert_val_of_notMem he,incidence_cons,incidence_cons]
          split_ifs <;> omega

/-- Traverse the prescribed edges, a connected spanning subgraph T, and
at most one additional copy of each edge of T. -/
theorem augmented_circuit [Fintype V] {T : SimpleGraph V} (sub : T ≤ G) (conn : T.Connected)
    (root : V) (W : Multiset (Sym2 V)) (allowed : ∀ e ∈ W, e ∈ G.edgeSet) :
    ∃ F : Finset (Sym2 V), F ⊆ T.edgeFinset ∧ ∃ p : G.Walk root root,
      (p.edges : Multiset _) = W + T.edgeFinset.val + F.val := by
  classical
  let B := W + T.edgeFinset.val
  have okB (e) (h : e ∈ B) : e ∈ G.edgeSet := by
    rcases Multiset.mem_add.mp h with w | t
    · exact allowed _ w
    · exact (SimpleGraph.edgeSet_mono sub) (SimpleGraph.mem_edgeFinset.mp t)
  obtain ⟨Q,hQ,modQ⟩ := match_boundary conn B (fun e h => G.not_isDiag_of_mem_edgeSet (okB e h))
  obtain ⟨F,hF,modF⟩ := reduce_pairs Q
  have subF : F ⊆ T.edgeFinset := fun x hx => SimpleGraph.mem_edgeFinset.mpr (hQ _ (hF _ hx))
  refine ⟨F,subF,circuit (B+F.val) ?_ ?_ ?_⟩
  · intro e he
    rcases Multiset.mem_add.mp he with h | h
    · exact okB _ h
    · exact SimpleGraph.edgeSet_mono sub (hQ _ (hF _ h))
  · intro z
    have q := modQ z
    have f := modF z
    rw [incidence_add]
    split_ifs <;> omega
  · intro z
    apply (conn root z).mono
    intro x y xy
    exact ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
      (Or.inr (SimpleGraph.mem_edgeFinset.mpr xy)))),xy.ne⟩

end
end HiddenDegree.EulerMultiset
