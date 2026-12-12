import HiddenDegree.RowBlocks

namespace HiddenDegree.Enumeration.Projected

/-- The ranges for caps 24 and 25 each have thirteen heights. Separating
the reductions bounds the number of simultaneous bitmap calculations. -/
theorem join_thirteen {d ε M : Nat} {look : Nat → Nat → Nat} {n : Nat}
    (size : M/2=12)
    (a : piece d ε M look n [0,1,2]=true)
    (b : piece d ε M look n [3,4,5]=true)
    (c : piece d ε M look n [6,7,8]=true)
    (e : piece d ε M look n [9,10]=true)
    (f : piece d ε M look n [11,12]=true) :
    rowCheck d ε M look n=true := by
  have eq : List.range (M/2+1)=[0,1,2]++([3,4,5]++([6,7,8]++([9,10]++[11,12]))) := by
    rw [size]; decide
  unfold rowCheck
  unfold piece at *
  rw [eq,List.all_append,List.all_append,List.all_append,List.all_append,a,b,c,e,f]
  rfl

/-- Resolve the change from a row to a closure on arbitrary inputs. -/
theorem close_thirteen {d ε M : Nat} (size : M/2=12) (word : Nat → Nat)
    (h : rowCheck d ε M (fun _ => word) 12=true) : closedCheck d ε M word=true := by
  unfold closedCheck
  change rowCheck d ε M (fun _ => word) (M/2)=true
  rw [size]; exact h

end HiddenDegree.Enumeration.Projected
