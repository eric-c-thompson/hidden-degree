import HiddenDegree.CutChoiceCache
import HiddenDegree.CutExactRow

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

private def cases_14_0 : List Block := [
  (1050, [1, 7, 9]),
  (1169, [3, 4, 6, 7]),
  (2753, [5, 11]),
  (2820, [5, 7, 13]),
  (2821, [7, 13]),
  (2822, [5, 7, 13]),
  (3098, [1, 7, 9]),
  (4202, [3, 9]),
  (4388, [7, 8, 10, 11]),
  (4649, [3, 5, 9]),
  (4745, [5, 9, 11]),
  (5146, [1, 7])]

private def v_14_0 : List Nat := [
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffff0000000000000000ffff0000ffffffff0000,
  0xffff000000000000ffffffffffff0000000000000000ffff,
  0xffff00000000ffffffffffff000000000000,
  0xffffffffffff0000ffffffff00000000000000000000ffff,
  0xffff0000000000000000ffff0000000000000000ffffffff,
  0xffffffffffff0000000000000000000000000000,
  0xffff0000000000000000ffff00000000,
  0xffff0000000000000000000000000000ffffffff0000,
  0xffff00000000ffffffffffff000000000000,
  0xffffffff000000000000ffffffffffffffff00000000,
  0xffff0000000000000000ffff0000000000000000ffffffff,
  0xffffffffffffffffffff00000000,
  0xffffffffffffffffffff0000000000000000000000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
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

private def u_14_0 : List Nat := [
  0x0,
  0xaaaa0000000000000000aaaa00000000000000000000aaaa,
  0x0,
  0xaaaa0000aaaa00000000000000000000aaaa0000,
  0xcccc0000,
  0xaaaacccc000000000000aaaa0000aaaaaaaa00000000,
  0xf0f00000,
  0xcccc00000000aaaa0000ccccccccaaaacccc0000ff00cccc,
  0xcccc00000000000000000000000000000000,
  0xccccf0f00000ccccf0f000000000000000000000f0f0,
  0xf0f000000000000000000000000000000000,
  0xf0f00000ff0000000000000000000000cccc00000000,
  0x0,
  0xf0f0ccccf0f0000000000000,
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

private def a_14_0 : List Nat := [
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xaaaaffffffffffffffffaaaaffffffffffffffffffffaaaa,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffaaaaffffaaaaffffffffffffffffffffaaaaffff,
  0xffffffffffffffffffffffffffffffffffffffffccccffff,
  0xffffaaaaccccffffffffffffaaaaffffaaaaaaaaffffffff,
  0xfffffffffffffffffffffffffffffffffffffffff0f0ffff,
  0xccccffffffffaaaaffffccccccccaaaaccccffffff00cccc,
  0xffffffffffffccccffffffffffffffffffffffffffffffff,
  0xffffccccf0f0ffffccccf0f0fffffffffffffffffffff0f0,
  0xfffffffffffff0f0ffffffffffffffffffffffffffffffff,
  0xfffff0f0ffffff00ffffffffffffffffffffccccffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xfffffffffffffffffffffffff0f0ccccf0f0ffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffff]

private theorem checked_14_0 : ValidBlock 14 13 0 98 7 :=
  certify_cached (bs := cases_14_0) (d := 4) v_14_0 u_14_0 a_14_0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem group_14_0 (h : Nat) (lower : 0≤h) (upper : h<1) : ValidBlock 14 13 h 98 7 := by
  interval_cases h
  · exact checked_14_0

theorem extrema_14 : ExactRow 14 98 7 := by
  apply exact_of_upper (row := row_14) (by simp [table])
  apply all_sets (w := 13) (r := 14) (t := 98) (p := 7)
  intro h bound
  change h<1 at bound
  exact group_14_0 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
