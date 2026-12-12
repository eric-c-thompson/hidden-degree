import HiddenDegree.CutChoiceCache
import HiddenDegree.CutExactRow

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

private def cases_17_0 : List Block := [
  (9242, [1, 7, 9]),
  (10923, [5, 9, 13]),
  (20771, [7, 8, 14]),
  (22564, [8, 10, 16]),
  (43691, [5, 9, 13]),
  (50314, [3, 9, 10]),
  (50315, [9, 10]),
  (53539, [7, 8]),
  (54612, [4, 8, 12]),
  (54613, [4, 8, 12])]

private def v_17_0 : List Nat := [
  0xffffffffffffffffffff,
  0xff00ffff00ff00ffff00,
  0xffffffff00ffffff,
  0xffff00000000ff000000,
  0xffffff0000ffff,
  0xffff00000000000000ff,
  0xff0000ffffffff00,
  0xffff0000000000000000,
  0xffffff0000ff00,
  0xffffff00000000ff0000,
  0xff0000ff00,
  0xffff00ffff00000000ff,
  0xffff00ff00,
  0xffffff000000ffff0000,
  0xff0000ffff,
  0xffffffffff00ffff0000,
  0xffffffffffff00000000,
  0xffffffffffffffffffff,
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
  0x0,
  0x0]

private def u_17_0 : List Nat := [
  0x0,
  0xaa,
  0x0,
  0xaa0000000000,
  0xaaaa0000000000000000,
  0xaa0000aa00,
  0x0,
  0xaa00000000aa00cc,
  0xcccccc000000aacc0000,
  0xaacccc0000ccf0,
  0xccf000cc000000,
  0x0,
  0xf0f00000000000000000,
  0xf00000f000,
  0xf00000,
  0x0,
  0xf0000000,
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
  0x0,
  0x0,
  0x0]

private def a_17_0 : List Nat := [
  0xffffffffffffffffffff,
  0xffffffffffffffffffaa,
  0xffffffffffffffffffff,
  0xffffffffaaffffffffff,
  0xaaaaffffffffffffffff,
  0xffffffffffaaffffaaff,
  0xffffffffffffffffffff,
  0xffffaaffffffffaaffcc,
  0xccccccffffffaaccffff,
  0xffffffaaccccffffccf0,
  0xffffffccf0ffccffffff,
  0xffffffffffffffffffff,
  0xf0f0ffffffffffffffff,
  0xfffffffffff0fffff0ff,
  0xfffffffffffffff0ffff,
  0xffffffffffffffffffff,
  0xfffffffffffff0ffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff,
  0xffffffffffffffffffff]

private theorem checked_17_0 : ValidBlock 17 16 0 130 9 :=
  certify_cached (bs := cases_17_0) (d := 3) v_17_0 u_17_0 a_17_0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem group_17_0 (h : Nat) (lower : 0≤h) (upper : h<1) : ValidBlock 17 16 h 130 9 := by
  interval_cases h
  · exact checked_17_0

theorem extrema_17 : ExactRow 17 130 9 := by
  apply exact_of_upper (row := row_17) (by simp [table])
  apply all_sets (w := 16) (r := 17) (t := 130) (p := 9)
  intro h bound
  change h<1 at bound
  exact group_17_0 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
