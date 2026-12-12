import HiddenDegree.LadderCertificateBounds

/-! Numeric columns of the six supplementary ladder certificates. Each row
refers to the actual augmented spectrum and its signed minimum-degree defect. -/
namespace HiddenDegree.LadderSixRows
open LadderHeights LadderDistance GridBands EvenShadow

def Row (d m : ℕ) (hm : 2≤m) (size cap travel lower : ℕ) : Prop :=
  let n := m^d-1
  let C := grid d m hm
  m^d=size ∧
    IsGreatest (↑(augmentedSpectrum (labels C.v n) (C.v n)) : Set ℕ) cap ∧
    GridBands.length C.v n=travel ∧
    (lower:ℤ) ≤ PositiveDefect.defect (realizable C) (center_reached C (Nat.le_refl n))

private theorem from_certificate {d m size cap travel lower t : ℕ} (hm : 2≤m)
    (certificate :
      let n := m^d-1
      let v := center (by omega : 0<m) d
      m^d=size ∧ 0<n ∧ t≤n ∧ (∀ i : Fin (n+1), v i≤v t) ∧
      2*v t+10=cap ∧ GridBands.length v n=travel ∧
      (lower:ℤ) ≤ (v n:ℤ)+(travel:ℤ)-16*(n:ℤ)-8) : Row d m hm size cap travel lower := by
  let C := grid d m hm
  let n := m^d-1
  obtain ⟨sz,hn,ht,maximal,maxeq,len,lb⟩ := certificate
  change (∀ i : Fin (n+1), C.v i≤C.v t) at maximal
  change 2*C.v t+10=cap at maxeq
  have top := LadderCertificateBounds.greatest (v := C.v) ht
    (fun i hi => maximal ⟨i,by omega⟩)
  have estimate := LadderCertificateBounds.defect_lower C hn
  change GridBands.length C.v n=travel at len
  rw [len] at estimate
  exact ⟨sz, maxeq ▸ top, len, lb.trans estimate⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem grid_1_2 : Row 1 2 (by decide) 2 26250 13120 26216 :=
  from_certificate (t := 1) (by decide) (by decide +kernel)

theorem grid_1_3 : Row 1 3 (by decide) 3 77706 76032 77656 :=
  from_certificate (t := 1) (by decide) (by decide +kernel)

theorem grid_2_2 : Row 2 2 (by decide) 4 186890 275392 368584 :=
  from_certificate (t := 1) (by decide) (by decide +kernel)

theorem grid_2_4 : Row 2 4 (by decide) 16 2813194 20238144 21626632 :=
  from_certificate (t := 11) (by decide) (by decide +kernel)

theorem grid_3_3 : Row 3 3 (by decide) 27 8001162 100555776 100726744 :=
  from_certificate (t := 9) (by decide) (by decide +kernel)

theorem grid_3_8 : Row 3 8 (by decide) 512 1089190794 258521431616 259040206856 :=
  from_certificate (t := 455) (by decide) (by decide +kernel)

end HiddenDegree.LadderSixRows
