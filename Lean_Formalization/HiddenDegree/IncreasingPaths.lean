import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sum

/-! An increasing path partition for finite ordered undirected graphs. -/
namespace HiddenDegree.IncreasingPaths
open Finset SimpleGraph

/-- Match each vertex to a larger neighbor or to one of at most α terminal slots. -/
theorem exists_successor {V : Type*} [LinearOrder V] [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → V ⊕ Fin G.indepNum, Function.Injective f ∧
      ∀ x y, f x = Sum.inl y → x < y ∧ G.Adj x y := by
  classical
  let up (x : V) := Finset.univ.filter (fun y => x < y ∧ G.Adj x y)
  let choices (x : V) := (up x).disjSum (Finset.univ : Finset (Fin G.indepNum))
  have hall (s : Finset V) : s.card ≤ (s.biUnion choices).card := by
    obtain rfl | ⟨v,hv⟩ := s.eq_empty_or_nonempty
    · simp
    let n := s.biUnion up
    have excl {a b : V} (ha : a ∈ s \ n) (hb : b ∈ s \ n)
        (ab : a < b) (adj : G.Adj a b) : False :=
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_biUnion.mpr
        ⟨a,(Finset.mem_sdiff.mp ha).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab,adj⟩⟩)
    have ind : G.IsIndepSet ((s \ n : Finset V) : Set V) := by
      intro a ha b hb ne adj
      rcases lt_or_gt_of_ne ne with h | h
      · exact excl ha hb h adj
      · exact excl hb ha h adj.symm
    have sub : s ⊆ (s \ n) ∪ n := by
      intro x hx
      by_cases h : x ∈ n <;> simp [hx,h]
    have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have eq : s.biUnion choices = n.disjSum Finset.univ := by
      ext z
      cases z with
      | inl y => simp [choices,n,Finset.mem_biUnion]
      | inr d => simpa [choices,Finset.mem_biUnion] using (show ∃ a, a ∈ s from ⟨v,hv⟩)
    rw [eq,Finset.card_disjSum,Finset.card_univ,Fintype.card_fin]
    have := ind.card_le_indepNum
    omega
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  refine ⟨f,inj,?_⟩
  intro x y eq
  have h := hf x
  rw [eq] at h
  exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp h)).2

/-- Consecutive vertices use the chosen successor. The final vertex uses slot `d`. -/
def Follows {V D : Type*} (f : V → V ⊕ D) (d : D) : List V → Prop
  | [] => True
  | [a] => f a = .inr d
  | a :: b :: bs => f a = .inl b ∧ Follows f d (b :: bs)

private theorem terminal {V D : Type*} {f : V → V ⊕ D} {d : D} {a : V} {l : List V}
    (h : Follows f d (a :: l)) : ∃ z ∈ a :: l, f z = .inr d := by
  induction l generalizing a with
  | nil => exact ⟨a,by simp,h⟩
  | cons b bs ih =>
    obtain ⟨z,hz,he⟩ := ih h.2
    exact ⟨z,List.mem_cons_of_mem _ hz,he⟩

private theorem head_or_pred {V D : Type*} {f : V → V ⊕ D} {d : D} {l : List V} {y : V}
    (h : Follows f d l) (hy : y ∈ l) :
    (∃ t, l = y :: t) ∨ ∃ z ∈ l, f z = .inl y := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl ⟨_,rfl⟩
    cases l with
    | nil => simp at hy
    | cons b bs =>
      rcases ih h.2 hy with ⟨t,eq⟩ | ⟨z,hz,he⟩
      · have e := (List.cons.inj eq).1
        exact Or.inr ⟨a,by simp,e ▸ h.1⟩
      · exact Or.inr ⟨z,List.mem_cons_of_mem _ hz,he⟩

private theorem chains_of_follows {V D : Type*} {f : V → V ⊕ D} {d : D}
    {R : V → V → Prop} (edges : ∀ x y, f x = .inl y → R x y)
    {l : List V} (h : Follows f d l) : l.IsChain R := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs => exact List.isChain_cons_cons.mpr ⟨edges _ _ h.1,ih h.2⟩

private theorem lists_on_closed_set {V D : Type*} [LinearOrder V] {f : V → V ⊕ D}
    (inj : Function.Injective f) (inc : ∀ x y, f x = .inl y → x < y)
    (s : Finset V) (closed : ∀ x ∈ s, ∀ y, f x = .inl y → y ∈ s) :
    ∃ P : D → List V, (∀ d, Follows f d (P d)) ∧
      (∀ x, x ∈ s ↔ ∃ d, x ∈ P d) ∧
      ∀ x i j, x ∈ P i → x ∈ P j → i = j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain rfl | hs := s.eq_empty_or_nonempty
    · exact ⟨fun _ => [],fun _ => trivial,by simp,by simp⟩
    let m := s.min' hs
    have hm : m ∈ s := s.min'_mem hs
    have smaller : ∀ x ∈ s.erase m, ∀ y, f x = .inl y → y ∈ s.erase m := by
      intro x hx y he
      have hxs := Finset.mem_of_mem_erase hx
      have lt := lt_of_le_of_lt (s.min'_le x hxs) (inc x y he)
      exact Finset.mem_erase.mpr ⟨lt.ne',closed x hxs y he⟩
    obtain ⟨P,fit,cover,disj⟩ := ih _ (Finset.erase_ssubset hm) smaller
    have outside (d : D) : m ∉ P d := fun h =>
      Finset.notMem_erase m s ((cover m).mpr ⟨d,h⟩)
    have slot : ∃ d, Follows f d (m :: P d) := by
      cases he : f m with
      | inr d =>
        refine ⟨d,?_⟩
        cases hp : P d with
        | nil => exact he
        | cons a l =>
          obtain ⟨z,hz,endz⟩ := terminal (hp ▸ fit d)
          have eq := inj (endz.trans he.symm)
          exact False.elim (outside d (hp ▸ eq ▸ hz))
      | inl y =>
        have hy := Finset.mem_erase.mpr ⟨(inc m y he).ne',closed _ hm _ he⟩
        obtain ⟨d,hd⟩ := (cover y).mp hy
        refine ⟨d,?_⟩
        rcases head_or_pred (fit d) hd with ⟨t,hp⟩ | ⟨z,hz,ez⟩
        · rw [hp]
          exact ⟨he,hp ▸ fit d⟩
        · exact False.elim (outside d (inj (ez.trans he.symm) ▸ hz))
    obtain ⟨d,next⟩ := slot
    let Q := Function.update P d (m :: P d)
    have mem (x : V) (i : D) : x ∈ Q i ↔ (x = m ∧ i = d) ∨ x ∈ P i := by
      by_cases e : i = d <;> simp [Q,e]
    refine ⟨Q,?_,?_,?_⟩
    · intro i
      by_cases e : i = d
      · simpa [Q,e] using next
      · simpa [Q,e] using fit i
    · intro x
      constructor
      · intro hx
        by_cases e : x = m
        · exact ⟨d,(mem _ _).mpr (Or.inl ⟨e,rfl⟩)⟩
        · obtain ⟨i,hi⟩ := (cover x).mp (Finset.mem_erase.mpr ⟨e,hx⟩)
          exact ⟨i,(mem _ _).mpr (Or.inr hi)⟩
      · rintro ⟨i,hi⟩
        rcases (mem _ _).mp hi with ⟨rfl,_⟩ | old
        · exact hm
        · exact Finset.mem_of_mem_erase ((cover _).mpr ⟨i,old⟩)
    · intro x i j hi hj
      rcases (mem _ _).mp hi with ⟨rfl,rfl⟩ | oi
      · rcases (mem _ _).mp hj with ⟨_,rfl⟩ | oj
        · rfl
        · exact (outside j oj).elim
      · rcases (mem _ _).mp hj with ⟨rfl,_⟩ | oj
        · exact (outside i oi).elim
        · exact disj _ _ _ oi oj

/-- The increasing orientation has a vertex partition indexed by α slots.
Empty slots can be discarded. Every nonempty slot is one increasing path. -/
theorem increasing_path_partition {V : Type*} [LinearOrder V] [Fintype V] (G : SimpleGraph V) :
    ∃ P : Fin G.indepNum → List V,
      (∀ i, (P i).IsChain (fun x y => x < y ∧ G.Adj x y)) ∧
      ∀ x, ∃! i, x ∈ P i := by
  obtain ⟨f,inj,edges⟩ := exists_successor G
  obtain ⟨P,fit,cover,disj⟩ := lists_on_closed_set inj (fun x y h => (edges x y h).1)
    Finset.univ (fun _ _ y _ => Finset.mem_univ y)
  refine ⟨P,fun i => chains_of_follows edges (fit i),?_⟩
  intro x
  obtain ⟨i,hi⟩ := (cover x).mp (Finset.mem_univ x)
  exact ⟨i,hi,fun j hj => disj _ _ _ hj hi⟩

end HiddenDegree.IncreasingPaths
