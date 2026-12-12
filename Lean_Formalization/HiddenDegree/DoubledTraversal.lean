import HiddenDegree.EulerMultiset

/-! Start with a prescribed open path and insert an out-and-back for every
remaining edge copy. Its support, together with the extra edges, is connected. -/

namespace HiddenDegree.DoubledTraversal
open SimpleGraph
open scoped Classical

private theorem insertExcursion {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (visited : x ∈ p.support) (edge : G.Adj x y) :
    ∃ t : G.Walk u v, (t.edges : Multiset (Sym2 V)) =
      s(x,y) ::ₘ s(x,y) ::ₘ (p.edges : Multiset _) := by
  classical
  let left := p.takeUntil x visited
  let right := p.dropUntil x visited
  let excursion : G.Walk x x := .cons edge (.cons edge.symm .nil)
  have eq : left.append right = p := p.take_spec visited
  refine ⟨left.append (excursion.append right), ?_⟩
  conv_rhs => rw [← eq]
  simp only [SimpleGraph.Walk.edges_append, ← Multiset.coe_add]
  simp [excursion, Sym2.eq_swap]
  exact List.perm_middle.trans (List.Perm.cons _ List.perm_middle)

/-- Each copy of an extra edge is traversed twice. The prescribed start and
end vertices are retained, including when the initial walk has no edges. -/
theorem cover {V : Type*} {G : SimpleGraph V} {u v : V} (initial : G.Walk u v)
    (extra : Multiset (Sym2 V)) (allowed : ∀ e ∈ extra, e ∈ G.edgeSet)
    (spans : ∀ z, (SimpleGraph.fromEdgeSet
      {e | e ∈ (initial.edges : Multiset (Sym2 V)) + extra}).Reachable u z) :
    ∃ p : G.Walk u v, (p.edges : Multiset (Sym2 V)) =
      (initial.edges : Multiset _) + extra + extra := by
  classical
  let possible := (Finset.range (extra.card+1)).filter (fun n =>
    ∃ used : Multiset (Sym2 V), used ≤ extra ∧ used.card = n ∧
      ∃ p : G.Walk u v, (p.edges : Multiset _) = (initial.edges : Multiset _) + used + used)
  have mem (used : Multiset (Sym2 V)) (sub : used ≤ extra) (p : G.Walk u v)
      (eq : (p.edges : Multiset _) = (initial.edges : Multiset _) + used + used) :
      used.card ∈ possible :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Multiset.card_le_card sub)),
      used, sub, rfl, p, eq⟩
  have ne : possible.Nonempty :=
    ⟨_, mem 0 (Multiset.zero_le _) initial (by simp)⟩
  obtain ⟨used, sub, top, p, eq⟩ := (Finset.mem_filter.mp (possible.max'_mem ne)).2
  obtain ⟨rest, decomp⟩ := exists_add_of_le sub
  by_cases done : rest = 0
  · have h : extra = used := by simpa [done] using decomp
    exact ⟨p, by simpa [h] using eq⟩
  have hit : ∃ x y, x ∈ p.support ∧ s(x,y) ∈ rest := by
    by_contra! miss
    have all (z) : z ∈ p.support := by
      have reach := ((SimpleGraph.fromEdgeSet
        {e | e ∈ (initial.edges : Multiset (Sym2 V)) + extra}).reachable_iff_reflTransGen u z).mp (spans z)
      induction reach with
      | refl => exact p.start_mem_support
      | @tail x y _ adj hx =>
        have he : s(x,y) ∈ (initial.edges : Multiset (Sym2 V)) + extra := adj.1
        rw [decomp, Multiset.mem_add, Multiset.mem_add] at he
        rcases he with he | he | he
        · apply p.snd_mem_support_of_mem_edges
          change s(x,y) ∈ (p.edges : Multiset (Sym2 V))
          simp [eq, he]
        · apply p.snd_mem_support_of_mem_edges
          change s(x,y) ∈ (p.edges : Multiset (Sym2 V))
          simp [eq, he]
        · exact (miss x y hx he).elim
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr done)
    induction e using Sym2.ind with
    | _ x y => exact miss x y (all x) he
  obtain ⟨x, y, hx, he⟩ := hit
  have edge : G.Adj x y := allowed _ (decomp ▸ Multiset.mem_add.mpr (Or.inr he))
  obtain ⟨t, ht⟩ := insertExcursion p hx edge
  have sub' : s(x,y) ::ₘ used ≤ extra := by
    rw [decomp, ← Multiset.cons_erase he, Multiset.add_cons]
    exact Multiset.cons_le_cons _ (le_add_of_nonneg_right (Multiset.zero_le _))
  have bigger := possible.le_max' _ (mem (s(x,y) ::ₘ used) sub' t (by
    rw [ht, eq]
    simp [Multiset.add_cons, Multiset.cons_add]))
  have limited : (s(x,y) ::ₘ used).card ≤ possible.max' ne := bigger
  simp only [Multiset.card_cons] at limited
  omega

end HiddenDegree.DoubledTraversal
