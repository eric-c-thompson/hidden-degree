import HiddenDegree.RootedPaths
import HiddenDegree.LadderDistance

namespace HiddenDegree.RootedTransfer
open Walk RootedPaths LadderHeights LadderDistance LadderTravel EvenShadow PositiveDefect GridBands
noncomputable section

theorem excess {R n : Nat} (s : Sequence R n) (hn : 0 < n) :
    (R:ℤ)*(n:ℤ) < defect (realizable (centers s)) (center_reached (centers s) (Nat.le_refl n)) := by
  let C := centers s
  let real := realizable C
  let reach := center_reached C (Nat.le_refl n)
  have travel := GridBands.travel (n := n) (H := R+1) (f := s.x) (fun i hi => Nat.lt_succ_of_le (s.bound i hi))
  have step : 10*(R+1)-(R+1)=9*(R+1) := by omega
  rw [step] at travel
  change 64*(9*(R+1))*n ≤ GridBands.length C.v n at travel
  have geometric : 64*(9*((R:ℤ)+1))*(n:ℤ) ≤ (GridBands.length C.v n:ℤ) := by exact_mod_cast travel
  have pair := (defect_bounds C hn).1
  change (C.v n:ℤ)+GridBands.length C.v n-48*(n:ℤ)-8 ≤ defect real reach at pair
  have nr : (1:ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  change (R:ℤ)*(n:ℤ) < defect real reach
  nlinarith [mul_nonneg (Int.natCast_nonneg R) (Int.natCast_nonneg n),Int.natCast_nonneg (C.v n)]

theorem lower {R : Nat} (pos : 0 < R) : R*longest R ≤ maximum (1408*(R+1)+10) := by
  let n := longest R
  let s : Sequence R n := Classical.choice (RootedPaths.attained R)
  let C := centers s
  have hn : 0 < n := RootedPaths.positive pos
  let real := realizable C
  let reach := center_reached C (Nat.le_refl n)
  have hcap (a) (ha : a∈augmentedSpectrum (labels C.v n) (C.v n)) := LadderTravel.cap C ha
  have hpos : 0 < C.v n := (show 0 < 64 by decide).trans_le (positive_center C (Nat.le_refl _) hn)
  have member : (defect real reach).toNat∈values (1408*(R+1)+10) :=
    Or.inr ⟨_,real,_,hpos,reach,hcap,rfl⟩
  have bound : (defect real reach).toNat ≤ maximum (1408*(R+1)+10) :=
    le_csSup ⟨_,fun _ h => pointwise h⟩ member
  have low := (excess s hn).le
  have lowNat : R*n ≤ (defect real reach).toNat := by
    have conv : ((R*n:Nat):ℤ) ≤ defect real reach := by simpa using low
    omega
  exact lowNat.trans bound

theorem transfer {R : Nat} (pos : 0 < R) : maximum (2*R+2) ≤ R*(1+longest R) ∧
    R*longest R ≤ maximum (1408*(R+1)+10) := ⟨RootedPaths.upper R, lower pos⟩

end
end HiddenDegree.RootedTransfer
