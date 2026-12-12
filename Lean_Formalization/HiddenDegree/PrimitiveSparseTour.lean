import HiddenDegree.PrimitiveTreeCheck
import Mathlib.Data.Finset.Sort

namespace HiddenDegree.PrimitiveCertificateTree
open Walk FigureTwo

/-- A vertex other than the root has a parent exactly when it is a
second endpoint. Check this once for the whole set of vertices. -/
def sparseChecks (q : Nat) : Prop :=
  nodes q = insert 0 ((edges q).image Prod.snd) ∧
  (∀ e∈edges q,e.1<e.2) ∧ (edges q).card+1=(nodes q).card ∧
  emitted q=(enlarged q).toFinset ∧ cost q≤40*(2*q)+64

instance (q) : Decidable (sparseChecks q) := by unfold sparseChecks; infer_instance

theorem checks_of_sparse {q} (h : sparseChecks q) : Checks q := by
  apply checks_of_list
  refine ⟨by rw [h.1]; exact Finset.mem_insert_self ..,?_,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩
  intro y hy ne
  rw [h.1] at hy
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hy).resolve_left ne)
  exact ⟨e.1,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩),h.2.1 _ he,he⟩

/-- The original list before passing to the finite set of edges. -/
def edgeList (q : Nat) : List (Nat × Nat) :=
  let r := 2*q
  [(0,5),(0,4),(4,12),(8*(r-1),8*r)] ++ lane r 1 8 true ++ lane r 3 8 true ++
    lane (2*r) 1 4 false ++ lane (2*r) 3 4 false

/-- Only the actual children need sorting. Insertion sort here recurses
on a list, so the kernel can reduce every branch of the checked tour. -/
def children (q x : Nat) :=
  (((edgeList q).filter (fun e => e.1=x ∧ e.2<16*q+1)).map Prod.snd).dedup.insertionSort (· ≤ ·)

theorem children_eq (q x : Nat) :
    children q x = (List.range (16*q+1)).filter (fun y => (x,y)∈edges q) := by
  let ys := (List.range (16*q+1)).filter (fun y => (x,y)∈edges q)
  have nodup : (children q x).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _)
  have eq : (children q x).toFinset=ys.toFinset := by
    ext y
    have source : edges q=(edgeList q).toFinset := rfl
    simp only [ys,children,source,List.mem_toFinset,List.mem_insertionSort,List.mem_dedup,
      List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a,b⟩,⟨mem,rfl,lt⟩,rfl⟩
      exact ⟨lt,mem⟩
    · rintro ⟨lt,mem⟩
      exact ⟨(x,y),⟨mem,rfl,lt⟩,rfl⟩
  have sorted : (children q x).Sorted (· ≤ ·) := List.sorted_insertionSort _ _
  rw [←(List.toFinset_sort _ nodup).mpr sorted,eq]
  exact (List.toFinset_sort _ (List.nodup_range.filter _)).mpr ((List.sorted_le_range _).filter _)

def sparseRoute (q : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,x => (children q x).flatMap (fun y => y::sparseRoute q k y++[x])

theorem sparseRoute_eq (q k x : Nat) : sparseRoute q k x=route q k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [sparseRoute,route,children_eq,ih]

def code : List Nat → Nat
  | [] => 0
  | a::as => 2^a ||| code as

private theorem bit (xs : List Nat) (a : Nat) : (code xs).testBit a=true ↔ a∈xs := by
  induction xs with
  | nil => simp [code]
  | cons b xs ih =>
    simp only [code,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def sparseTourChecks (q : Nat) : Prop :=
  let xs := sparseRoute q (16*q+1) 0
  endpoint 0 xs=0 ∧ code (emissions 0 0 xs)=code (enlarged q) ∧ Walk.length 0 xs=2*cost q

instance (q) : Decidable (sparseTourChecks q) := by unfold sparseTourChecks; dsimp only; infer_instance

theorem tour_of_sparse {q} (h : sparseTourChecks q) : TourChecks q := by
  simp only [sparseTourChecks,sparseRoute_eq] at h
  refine ⟨h.1,?_,h.2.2⟩
  ext a
  simp only [tour,List.mem_toFinset,←bit,h.2.1]

end HiddenDegree.PrimitiveCertificateTree
