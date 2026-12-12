import HiddenDegree.CutChoiceCheck

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutChoiceBounds CutParallelGates CutParallelTally CutParallelCoverage

/-- A finite column cache. Outside its declared range the lookup goes
back to the original function, so substitution is extensional. -/
def cached (n : Nat) (xs : List Nat) (f : Nat → Nat) (k : Nat) :=
  if k<n then xs[k]?.getD 0 else f k

def matchesColumn (n : Nat) (xs : List Nat) (f : Nat → Nat) :=
  (List.range n).all (fun k => xs[k]?.getD 0 == f k)

theorem cached_eq {n xs f} (h : matchesColumn n xs f=true) : cached n xs f=f := by
  funext k
  unfold cached
  split
  · exact beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr (by assumption)))
  · rfl

def vCol (r w h d : Nat) (bs : List Block) (x : Nat) :=
  pack (2^d) (vertex r w h d x) bs
def uCol (d : Nat) (bs : List Block) (x : Nat) :=
  pack (2^d) (selected d x) bs
def aCol (d : Nat) (bs : List Block) (x : Nat) :=
  pack (2^d) (permitted d x) bs

def runCached (r w h d t p : Nat) (bs : List Block) (v u a : List Nat) :=
  let mask := CutChoiceColumns.top d bs
  excess r mask t p (refined mask r
    (cached (2*r+1) v (vCol r w h d bs))
    (cached (2*r+1) u (uCol d bs))
    (cached (2*r+1) a (aCol d bs)))

/-- Each number supplied by the producer is compared to its defining
expression in the kernel before the cache can affect the upper bound. -/
theorem certify_cached {r w h d t p : Nat} {bs : List Block} (v u a : List Nat)
    (allRows : flagged r w h t p=exceptional (bs.map Prod.fst))
    (size : ∀ b∈bs,b.2.length≤d)
    (hv : matchesColumn (2*r+1) v (vCol r w h d bs)=true)
    (hu : matchesColumn (2*r+1) u (uCol d bs)=true)
    (ha : matchesColumn (2*r+1) a (aCol d bs)=true)
    (ok : runCached r w h d t p bs v u a=0) :
    ValidBlock r w h t p := by
  apply certify allRows size
  unfold runCached at ok
  rw [cached_eq hv,cached_eq hu,cached_eq ha] at ok
  exact ok

end HiddenDegree.CutChoiceCheck
