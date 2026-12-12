import HiddenDegree.PositiveDefect
import HiddenDegree.GridBands
import HiddenDegree.LadderHeights

namespace HiddenDegree.RootedPaths
open Walk MidpointGraphs EvenShadow PositiveDefect LadderHeights GridBands
noncomputable section

/-- Only sums between nonconsecutive entries are excluded. Distinct
consecutive pairs can have the same sum. Indices past n are immaterial. -/
structure Sequence (R n : Nat) where
  x : Nat → Nat
  origin : x 0=0
  bound : ∀ i ≤ n, x i ≤ R
  injective : ∀ i ≤ n, ∀ j ≤ n, x i=x j → i=j
  exclude : ∀ i ≤ n, ∀ j ≤ n, i+1 < j →
    (∀ k ≤ n, x i+x j ≠ 2*x k) ∧ (∀ k < n, x i+x j ≠ x k+x (k+1))

def lengths (R : Nat) : Set Nat := {n | Nonempty (Sequence R n)}
def longest (R : Nat) := sSup (lengths R)

private theorem length_le {R n} (s : Sequence R n) : n ≤ R := by
  let f (i : Fin (n+1)) : Fin (R+1) := ⟨s.x i,Nat.lt_succ_of_le (s.bound i (by omega))⟩
  have inj : Function.Injective f := fun i j eq => Fin.ext (s.injective i (by omega) j (by omega) (congrArg Fin.val eq))
  have := Fintype.card_le_of_injective f inj
  simpa using this

theorem le_longest {R n} (s : Sequence R n) : n ≤ longest R :=
  le_csSup (s := lengths R) ⟨R,fun _ h => length_le (Classical.choice h)⟩ ⟨s⟩

theorem attained (R : Nat) : Nonempty (Sequence R (longest R)) := by
  have origin : Sequence R 0 := ⟨fun _ => 0,rfl,fun _ _ => Nat.zero_le R,by intros; omega,by intros; omega⟩
  exact Nat.sSup_mem (s := lengths R) ⟨0,⟨origin⟩⟩ ⟨R,fun _ h => length_le (Classical.choice h)⟩

theorem positive {R : Nat} (pos : 0 < R) : 0 < longest R := by
  have one : Sequence R 1 := ⟨id,rfl,by intro i hi; change i ≤ R; omega,
    by intro i _ j _ e; exact e,by intros; omega⟩
  exact le_longest one

private def from_path {A : List Nat} {R : Nat} (cap : ∀ x∈vertices A, x ≤ R)
    {u v : vertices A} (zero : u.val=0) (p : (reachableGraph A).Walk u v) (hp : InducedPath p) :
    Sequence R p.length where
  x k := (p.getVert k).val
  origin := by simpa using zero
  bound i _ := cap _ (p.getVert i).property
  injective i hi j hj eq := hp.1.getVert_injOn hi hj (Subtype.ext eq)
  exclude := by
    intro i hi j hj far
    have ne : p.getVert i≠p.getVert j := fun e => by have := hp.1.getVert_injOn hi hj e; omega
    have forbidden : (p.getVert i).val+(p.getVert j).val∉A := by
      intro mem
      have options := hp.2 (⟨i,by omega⟩ : Fin (p.length+1)) (⟨j,by omega⟩ : Fin (p.length+1)) ⟨ne,mem⟩
      rcases options with e | e <;> dsimp at e <;> omega
    constructor
    · intro k _ eq
      apply forbidden; rw [eq]; exact (mem_vertices.mp (p.getVert k).property).formal
    · intro k hk eq
      apply forbidden; rw [eq]; exact (p.adj_getVert_succ hk).2

theorem upper (R : Nat) : maximum (2*R+2) ≤ R*(1+longest R) := by
  rcases PositiveDefect.attained (2*R+2) with z | ⟨A,real,u,_,reach,cap,e⟩
  · omega
  have heights (x) (rx : Reaches A 0 x) : x ≤ R := by
    have count : 2+2*x∈augmentedSpectrum A u := by
      apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨1+2*x,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,rx.formal,rfl⟩),by omega⟩
    have := cap _ count; omega
  have zero := ((root_component_criterion _).mp real).1
  let a : vertices A := ⟨0,mem_vertices.mpr (.refl (by simpa using zero))⟩
  let b : vertices A := ⟨u,mem_vertices.mpr reach⟩
  obtain ⟨p,hp⟩ := (reachable_connected zero).exists_walk_length_eq_dist a b
  have hc (x) (hx : x∈vertices A) := heights x (mem_vertices.mp hx)
  have ind := shortest_is_induced p hp
  have steps := le_longest (from_path hc (show a.val=0 from rfl) p ind)
  have travel : originalDistance real reach ≤ pathWeight p := Nat.sInf_le ⟨p,ind.1,rfl⟩
  have weight := (pathWeight_le hc p).trans (Nat.mul_le_mul_right R steps)
  have defect := distance_upper real reach
  have hi := heights _ reach
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm R (longest R)]
  omega

/-- Alternating the two bands turns any permitted rooted sequence into
centers satisfying exactly the sum restrictions needed for the ladder. -/
def centers {R n} (s : Sequence R n) : Centers n (R+1) where
  v := shifted (R+1) s.x
  positive := Nat.succ_pos _
  origin := by simp [shifted,s.origin]
  multiple := fun _ => dvd_mul_right ..
  bands := fun i hi => band (Nat.lt_succ_of_le (s.bound i hi))
  injective := by
    intro i hi j hj eq
    have small (k) (hk : k ≤ n) := Nat.lt_succ_of_le (s.bound k hk)
    have sums := recover_sum (small i hi) (small i hi) (small j hj) (small j hj) (congrArg (fun a : Nat => a+a) eq)
    exact s.injective i hi j hj (by omega)
  diagonal := by
    intro i hi j hj k hk eq
    have small (l) (hl : l ≤ n) := Nat.lt_succ_of_le (s.bound l hl)
    rw [two_mul] at eq
    obtain ⟨sum,parity⟩ := recover_sum (small i hi) (small j hj) (small k hk) (small k hk) eq
    have same : i=j := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with h | h
      · have bad := (s.exclude i hi j hj (by omega)).1 k hk; omega
      · have bad := (s.exclude j hj i hi (by omega)).1 k hk; omega
    subst j
    have index := s.injective i hi k hk (by omega)
    exact ⟨index,index⟩
  consecutive := by
    intro i hi j hj k hk eq
    have small (l) (hl : l ≤ n) := Nat.lt_succ_of_le (s.bound l hl)
    obtain ⟨sum,parity⟩ := recover_sum (small i hi) (small j hj) (small k (Nat.le_of_lt hk)) (small (k+1) hk) eq
    by_contra no
    by_cases h : i+1 < j
    · exact (s.exclude i hi j hj h).2 k hk sum
    · have h' : j+1 < i := by omega
      exact (s.exclude j hj i hi h').2 k hk (by omega)

end
end HiddenDegree.RootedPaths
