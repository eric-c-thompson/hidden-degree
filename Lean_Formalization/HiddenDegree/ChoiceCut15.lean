import HiddenDegree.CutChoiceCache
import HiddenDegree.CutExactRow

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

private def cases_15_0 : List Block := [
  (4387, [7, 8, 14]),
  (12578, [1, 7, 8]),
  (12579, [7, 8])]

private def v_15_0 : List Nat := [
  0xffffff,
  0xff00ff,
  0xffffff,
  0x0,
  0x0,
  0x0,
  0xffffff,
  0x0,
  0x0,
  0xffffff,
  0x0,
  0x0,
  0x0,
  0xffffff,
  0xffff00,
  0xffffff,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0]

private def u_15_0 : List Nat := [
  0x0,
  0xaa00,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xaaccaa,
  0xccf0cc,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0xf0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0]

private def a_15_0 : List Nat := [
  0xffffff,
  0xffaaff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xaaccaa,
  0xccf0cc,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xfffff0,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff,
  0xffffff]

private theorem checked_15_0 : ValidBlock 15 14 0 100 8 :=
  certify_cached (bs := cases_15_0) (d := 3) v_15_0 u_15_0 a_15_0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem group_15_0 (h : Nat) (lower : 0≤h) (upper : h<1) : ValidBlock 15 14 h 100 8 := by
  interval_cases h
  · exact checked_15_0

theorem extrema_15 : ExactRow 15 100 8 := by
  apply exact_of_upper (row := row_15) (by simp [table])
  apply all_sets (w := 14) (r := 15) (t := 100) (p := 8)
  intro h bound
  change h<1 at bound
  exact group_15_0 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
