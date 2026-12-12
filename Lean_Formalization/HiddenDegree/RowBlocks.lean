import HiddenDegree.RowCertificate

namespace HiddenDegree.Enumeration.Projected

def piece (d ε M : Nat) (look : Nat → Nat → Nat) (n : Nat) (js : List Nat) :=
  js.all fun j => look n j == combine d ε M look n j

theorem join26 {d : Nat} {look : Nat → Nat → Nat} {n : Nat}
    (a : piece d 0 26 look n [0,1,2,3]=true)
    (b : piece d 0 26 look n [4,5,6,7]=true)
    (c : piece d 0 26 look n [8,9,10]=true)
    (e : piece d 0 26 look n [11,12,13]=true) :
    rowCheck d 0 26 look n=true := by
  have eq : List.range (26/2+1)=[0,1,2,3]++([4,5,6,7]++([8,9,10]++[11,12,13])) := by decide
  unfold rowCheck
  unfold piece at *
  rw [eq,List.all_append,List.all_append,List.all_append,a,b,c,e]
  rfl

end HiddenDegree.Enumeration.Projected
