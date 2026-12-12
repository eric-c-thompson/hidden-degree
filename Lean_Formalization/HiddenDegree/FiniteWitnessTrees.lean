import HiddenDegree.FiniteWitnessGraphs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace HiddenDegree.ExtremalWitnesses.Trees
open SimpleGraph

abbrev Vertices (v : List Nat) := ↥v.toFinset

def graph (ε : Nat) (counts v : List Nat) : SimpleGraph (Vertices v) where
  Adj x y := x≠y ∧ ε+x.val+y.val∈counts
  symm := by intro x y h; exact ⟨h.1.symm,by simpa only [Nat.add_right_comm] using h.2⟩
  loopless := by intro x h; exact h.1 rfl

instance (ε : Nat) (counts v : List Nat) : DecidableRel (graph ε counts v).Adj :=
  fun x y => inferInstanceAs (Decidable (x≠y ∧ ε+x.val+y.val∈counts))

private def ball {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) : Nat → Finset V
  | 0 => {r}
  | n+1 => let s := ball G r n
           Finset.univ.filter fun x => x∈s ∨ ∃ y∈s,G.Adj y x

private theorem ball_reaches {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) (n : Nat) : ∀ x∈ball G r n,G.Reachable r x := by
  induction n with
  | zero =>
    intro x hx
    obtain rfl : x=r := by simpa [ball] using hx
    exact Reachable.refl _
  | succ n ih =>
    intro x hx
    obtain hx | ⟨y,hy,edge⟩ := (Finset.mem_filter.mp hx).2
    · exact ih x hx
    · exact (ih y hy).trans edge.reachable

private theorem tree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (n : Nat) (covers : ball G r n=Finset.univ)
    (count : Fintype.card G.edgeSet+1=Fintype.card V) : G.IsTree := by
  have reach (x : V) : G.Reachable r x := ball_reaches G r n x (covers ▸ Finset.mem_univ x)
  letI : Nonempty V := ⟨r⟩
  exact (isTree_iff_connected_and_card).mpr
    ⟨⟨fun x y => (reach x).symm.trans (reach y)⟩,by simpa only [Nat.card_eq_fintype_card] using count⟩

theorem even_tree : (graph 0 evenCounts evenVertices).IsTree :=
  tree _ ⟨1,by decide⟩ 3 (by decide) (by decide)

theorem odd_tree : (graph 1 oddCounts oddVertices).IsTree :=
  tree _ ⟨0,by decide⟩ 4 (by decide) (by decide)

end HiddenDegree.ExtremalWitnesses.Trees
