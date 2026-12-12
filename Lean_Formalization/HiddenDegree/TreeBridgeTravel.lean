import HiddenDegree.OpenCoverTravel
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace HiddenDegree.TreeBridgeTravel
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

/-- Every closed walk using a bridge crosses it at least twice, with arbitrary
repetitions elsewhere in the walk. -/
theorem twice {e : Sym2 V} (bridge : G.IsBridge e) {r : V} (p : G.Walk r r)
    (uses : e∈p.edges) : 2 ≤ p.edges.count e := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    have hx := p.fst_mem_support_of_mem_edges uses
    let c := p.rotate hx
    have hrot : c.edges.Perm p.edges := (p.rotate_edges hx).perm
    have hy := c.snd_mem_support_of_mem_edges (hrot.mem_iff.mpr uses)
    let one := c.takeUntil y hy
    let two := c.dropUntil y hy
    have eq : one.append two=c := c.take_spec hy
    have always := (isBridge_iff_adj_and_forall_walk_mem_edges.mp bridge).2
    have a : 0 < one.edges.count s(x,y) := List.count_pos_iff.mpr (always one)
    have b : 0 < two.edges.count s(x,y) := List.count_pos_iff.mpr (by simpa using always two.reverse)
    change 2 ≤ p.edges.count s(x,y)
    rw [← hrot.count_eq,← eq,SimpleGraph.Walk.edges_append,List.count_append]
    omega

theorem closed_counts (acyclic : G.IsAcyclic) {root : V} (p : G.Walk root root) {e : Sym2 V}
    (he : e∈p.edges) : 2 ≤ p.edges.count e :=
  twice (isAcyclic_iff_forall_edge_isBridge.mp acyclic (p.edges_subset_edgeSet he)) p he

/-- Closing an arbitrary walk by a return path bounds twice the weight of
its distinct used edges. The return walk may be the unique simple path. -/
theorem edge_weight_lower (acyclic : G.IsAcyclic) {u v : V} (p : G.Walk u v)
    (q : G.Walk v u) (w : Sym2 V → Nat) :
    2*(∑ e∈p.edges.toFinset, w e) ≤
      ((p.edges : Multiset _).map w).sum + ((q.edges : Multiset _).map w).sum := by
  classical
  let T := p.edges.toFinset
  let closed := p.append q
  have twiceUsed : T.val+T.val ≤ (closed.edges : Multiset _) := by
    apply Multiset.le_iff_count.mpr
    intro e
    rw [Multiset.count_add]
    by_cases he : e∈p.edges
    · have hit : e∈T := List.mem_toFinset.mpr he
      have count : T.val.count e=1 := Multiset.count_eq_one_of_mem T.nodup hit
      rw [count]
      have contained : e∈closed.edges := by simp [closed,he]
      simpa only [Multiset.coe_count] using closed_counts acyclic closed contained
    · have out : e∉T := by simpa [T] using he
      rw [Multiset.count_eq_zero.mpr out]
      simp
  obtain ⟨extra,balance⟩ := exists_add_of_le twiceUsed
  have le := congrArg (fun m : Multiset (Sym2 V) => (m.map w).sum) balance
  change ((closed.edges : Multiset _).map w).sum=((T.val+T.val+extra).map w).sum at le
  simp only [closed,SimpleGraph.Walk.edges_append,← Multiset.coe_add,
    Multiset.map_add,Multiset.sum_add] at le
  change ((p.edges : Multiset _).map w).sum + ((q.edges : Multiset _).map w).sum =
    (T.val.map w).sum + (T.val.map w).sum + (extra.map w).sum at le
  change 2*(T.val.map w).sum ≤ _
  rw [le]
  omega

end
end HiddenDegree.TreeBridgeTravel
