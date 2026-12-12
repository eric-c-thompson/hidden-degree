import HiddenDegree.CutChoiceCache
import HiddenDegree.CutExactRow

namespace HiddenDegree.CutChoiceCheck
open CutChoiceColumns CutParallelTally CutParallelCoverage FiniteCutUpper CutTableWitnesses
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8388608

private def cases_16_0 : List Block := [
  (4202, [3, 9, 11]),
  (4675, [5, 6, 8, 9]),
  (8775, [8, 9, 15]),
  (10819, [5, 9, 11, 15]),
  (10945, [5, 11]),
  (11009, [5, 7, 13]),
  (11012, [5, 7, 13]),
  (11013, [7, 13]),
  (11014, [5, 7, 13]),
  (11281, [3, 7, 15]),
  (12358, [5, 8, 9]),
  (12394, [3, 9, 11]),
  (12549, [7, 8, 11]),
  (12550, [7, 8, 11]),
  (12551, [7, 8, 11]),
  (12561, [3, 7, 8, 11]),
  (12565, [8, 11]),
  (16490, [3, 9, 11]),
  (16810, [5, 11]),
  (17434, [1, 9, 13]),
  (17478, [5, 8, 9, 13]),
  (20550, [5, 8, 9]),
  (20586, [3, 9]),
  (20613, [4, 7, 9, 12]),
  (20615, [7, 9, 12]),
  (20771, [7, 8]),
  (21574, [5, 8]),
  (21845, [4, 8, 12]),
  (24868, [7, 8, 10, 11]),
  (24874, [1, 5, 7, 11]),
  (25157, [8, 9]),
  (25159, [8, 9]),
  (28742, [5, 8, 9]),
  (28805, [4, 7, 9]),
  (28962, [1, 7, 8]),
  (28963, [7, 8])]

private def v_16_0 : List Nat := [
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffff0000ffff0000ffffffff00000000ffff0000ffffffffffff000000000000000000000000ffffffffffff0000ffff00000000ffff0000ffff0000ffffffffffffffffffff0000,
  0xffffffff0000ffffffff0000ffff00000000ffffffffffff0000ffffffffffffffffffffffff00000000ffffffff0000ffffffff0000ffff0000000000000000ffffffffffffffff,
  0xffffffffffffffff0000ffffffffffff0000ffffffff0000ffffffff000000000000ffff0000ffffffffffff0000ffff0000ffffffffffff000000000000ffff00000000,
  0xffff000000000000000000000000ffff00000000ffffffffffff00000000000000000000ffff0000000000000000000000000000000000000000ffff,
  0xffff0000000000000000000000000000ffff00000000ffffffff00000000000000000000ffff000000000000000000000000000000000000,
  0xffffffff0000000000000000ffffffff00000000ffff00000000ffff000000000000ffffffff00000000000000000000ffff0000000000000000000000000000000000000000ffff,
  0xffffffffffff00000000ffffffff000000000000ffffffffffff00000000ffff00000000000000000000ffffffff00000000000000000000ffffffffffffffffffff,
  0xffff00000000000000000000000000000000ffffffff0000000000000000ffff0000000000000000000000000000000000000000000000000000ffff0000000000000000,
  0xffffffff0000000000000000ffffffffffff0000ffff000000000000000000000000ffff0000ffffffffffffffffffff000000000000ffffffffffffffff00000000000000000000,
  0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000,
  0xffffffff00000000000000000000ffffffff000000000000000000000000000000000000ffff000000000000000000000000000000000000,
  0xffffffffffffffffffffffffffff000000000000,
  0xffffffffffffffff0000000000000000ffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffff00000000000000000000000000000000ffffffff,
  0xffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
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

private def u_16_0 : List Nat := [
  0x0,
  0xaaaa0000000000000000aaaa000000000000000000000000000000000000aaaa0000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0xaaaa0000000000000000aaaa0000aaaa000000000000aaaa0000aaaa00000000000000000000000000000000aaaa,
  0xaaaa00000000000000000000aaaa000000000000aaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xaaaa00000000cccc00000000aaaa0000000000000000aaaaaaaa0000aaaa0000000000000000000000000000aaaa0000aaaa0000aaaaaaaaaaaaaaaa0000aaaa0000,
  0xcccc0000,
  0xaaaacccccccc000000000000f0f0aaaa00000000aaaaaaaacccc0000000000000000000000000000ccccaaaaaaaaaaaa00000000ccccccccaaaacccccccc00000000000000000000,
  0xccccf0f00000ccccaaaaaaaa0000cccccccccccccccc000000000000cccccccc000000000000aaaaf0f0cccccccccccc0000cccc0000000000000000000000000000aaaaf0f00000,
  0xf0f0f0f0cccccccc00000000000000000000ccccf0f0ccccf0f0f0f0cccc0000cccc00000000000000000000ccccf0f0000000000000000000000000ccccccccff00cccc,
  0xf0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xff00ff00000000000000000000000000000000000000ccccf0f0ccccff00f0f0f0f0f0f0f0f0000000000000000000000000ccccf0f000000000f0f0,
  0xf0f000000000f0f0ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xff00f0f00000000000000000000000000000000000000000f0f0ccccf0f0f0f000000000000000000000,
  0x0,
  0xf0f000000000000000000000ff00f0f000000000,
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

private def a_16_0 : List Nat := [
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffaaaaffffffffffffffffaaaaffffffffffffffffffffffffffffffffffffaaaaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaffffffffffffffffaaaaffffaaaaffffffffffffaaaaffffaaaaffffffffffffffffffffffffffffffffaaaa,
  0xffffffffaaaaffffffffffffffffffffaaaaffffffffffffaaaaffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffaaaaffffffffccccffffffffaaaaffffffffffffffffaaaaaaaaffffaaaaffffffffffffffffffffffffffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaffffaaaaffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffccccffff,
  0xaaaaccccccccfffffffffffff0f0aaaaffffffffaaaaaaaaccccffffffffffffffffffffffffffffccccaaaaaaaaaaaaffffffffccccccccaaaaccccccccffffffffffffffffffff,
  0xccccf0f0ffffccccaaaaaaaaffffccccccccccccccccffffffffffffccccccccffffffffffffaaaaf0f0ccccccccccccffffccccffffffffffffffffffffffffffffaaaaf0f0ffff,
  0xfffffffff0f0f0f0ccccccccffffffffffffffffffffccccf0f0ccccf0f0f0f0ccccffffccccffffffffffffffffffffccccf0f0ffffffffffffffffffffffffccccccccff00cccc,
  0xfffffffffffffffffffffffffffff0f0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffffffffffffffccccf0f0ccccff00f0f0f0f0f0f0f0f0ffffffffffffffffffffffffccccf0f0fffffffff0f0,
  0xfffffffffffffffffffffffffffffffff0f0fffffffff0f0ff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00f0f0fffffffffffffffffffffffffffffffffffffffff0f0ccccf0f0f0f0ffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f0ffffffffffffffffffffff00f0f0ffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]

private theorem checked_16_0 : ValidBlock 16 15 0 128 8 :=
  certify_cached (bs := cases_16_0) (d := 4) v_16_0 u_16_0 a_16_0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem group_16_0 (h : Nat) (lower : 0≤h) (upper : h<1) : ValidBlock 16 15 h 128 8 := by
  interval_cases h
  · exact checked_16_0

theorem extrema_16 : ExactRow 16 128 8 := by
  apply exact_of_upper (row := row_16) (by simp [table])
  apply all_sets (w := 15) (r := 16) (t := 128) (p := 8)
  intro h bound
  change h<1 at bound
  exact group_16_0 h (by omega) (by omega)

end HiddenDegree.CutChoiceCheck
