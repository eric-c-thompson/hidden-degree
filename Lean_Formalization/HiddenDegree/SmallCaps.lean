import HiddenDegree.FiniteLowerCertificate

namespace HiddenDegree.Enumeration.Packed.SmallCaps
open PolynomialFibers

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def cell (table : List (List Nat)) (b j : Nat) : Nat :=
  (table[b]?.getD [])[j]?.getD 0
private def entry (row : List Nat) (j : Nat) : Nat := row[j]?.getD 0


private def c1p0 := cell [[0x2]]

private def c1p0Closed := entry [0x2]

private theorem c1p0Cert : upperCheck 2 0 1 0 c1p0 c1p0Closed=true := by decide

private theorem c1p0Upper : CoversAt 0 1 0 := upper_sound (d := 2) (by decide) _ _ c1p0Cert

private def c1p1 := cell [[0x4]]

private def c1p1Closed := entry [0x4]

private theorem c1p1Cert : upperCheck 2 1 1 0 c1p1 c1p1Closed=true := by decide

private theorem c1p1Upper : CoversAt 1 1 0 := upper_sound (d := 2) (by decide) _ _ c1p1Cert

private theorem c1p1Lower : 1≤extremalDegree 1 := by
  apply checked_lower (d := 2) (ε := 1) (M := 1) (b := 0) (B := 2)
    (by decide) (by decide) (by decide) (by decide) c1p1
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c1p1Cert).1).1
  · unfold Has; decide
  · intro impossible; omega

theorem cap_1 : extremalDegree 1=1 :=
  le_antisymm (extremal_upper c1p0Upper c1p1Upper (by decide) (by decide)) c1p1Lower

private def c2p0 := cell [[0x2,0x0],[0x2,0x80]]

private def c2p0Closed := entry [0x2,0x80]

private theorem c2p0Cert : upperCheck 3 0 2 1 c2p0 c2p0Closed=true := by decide

private theorem c2p0Upper : CoversAt 0 2 1 := upper_sound (d := 3) (by decide) _ _ c2p0Cert

private theorem c2p0Lower : 2≤extremalDegree 2 := by
  apply checked_lower (d := 3) (ε := 0) (M := 2) (b := 1) (B := 7)
    (by decide) (by decide) (by decide) (by decide) c2p0
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2p0Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

private def c2p1 := cell [[0x4,0x0]]

private def c2p1Closed := entry [0x4,0x0]

private theorem c2p1Cert : upperCheck 4 1 2 0 c2p1 c2p1Closed=true := by decide

private theorem c2p1Upper : CoversAt 1 2 0 := upper_sound (d := 4) (by decide) _ _ c2p1Cert

private theorem c2p1Lower : 1≤extremalDegree 2 := by
  apply checked_lower (d := 4) (ε := 1) (M := 2) (b := 0) (B := 2)
    (by decide) (by decide) (by decide) (by decide) c2p1
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c2p1Cert).1).1
  · unfold Has; decide
  · intro impossible; omega

theorem cap_2 : extremalDegree 2=2 :=
  le_antisymm (extremal_upper c2p0Upper c2p1Upper (by decide) (by decide)) c2p0Lower

private def c3p0 := cell [[0x2,0x0],[0x2,0x80]]

private def c3p0Closed := entry [0x2,0x80]

private theorem c3p0Cert : upperCheck 4 0 3 1 c3p0 c3p0Closed=true := by decide

private theorem c3p0Upper : CoversAt 0 3 1 := upper_sound (d := 4) (by decide) _ _ c3p0Cert

private theorem c3p0Lower : 2≤extremalDegree 3 := by
  apply checked_lower (d := 4) (ε := 0) (M := 3) (b := 1) (B := 7)
    (by decide) (by decide) (by decide) (by decide) c3p0
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3p0Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

private def c3p1 := cell [[0x4,0x0],[0x4004,0x4000]]

private def c3p1Closed := entry [0x4004,0x4000]

private theorem c3p1Cert : upperCheck 4 1 3 1 c3p1 c3p1Closed=true := by decide

private theorem c3p1Upper : CoversAt 1 3 1 := upper_sound (d := 4) (by decide) _ _ c3p1Cert

private theorem c3p1Lower : 3≤extremalDegree 3 := by
  apply checked_lower (d := 4) (ε := 1) (M := 3) (b := 1) (B := 14)
    (by decide) (by decide) (by decide) (by decide) c3p1
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c3p1Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

theorem cap_3 : extremalDegree 3=3 :=
  le_antisymm (extremal_upper c3p0Upper c3p1Upper (by decide) (by decide)) c3p1Lower

private def c4p0 := cell [[0x2,0x0,0x0],[0x2,0x80,0x0],[0x2,0xa0000080,0x80200000]]

private def c4p0Closed := entry [0x2,0xa0000080,0xa0200000]

private theorem c4p0Cert : upperCheck 5 0 4 2 c4p0 c4p0Closed=true := by decide

private theorem c4p0Upper : CoversAt 0 4 2 := upper_sound (d := 5) (by decide) _ _ c4p0Cert

private theorem c4p0Lower : 4≤extremalDegree 4 := by
  apply checked_lower (d := 5) (ε := 0) (M := 4) (b := 2) (B := 29)
    (by decide) (by decide) (by decide) (by decide) c4p0
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4p0Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

private def c4p1 := cell [[0x4,0x0,0x0],[0x4004,0x4000,0x0]]

private def c4p1Closed := entry [0x4004,0x4000,0x0]

private theorem c4p1Cert : upperCheck 6 1 4 1 c4p1 c4p1Closed=true := by decide

private theorem c4p1Upper : CoversAt 1 4 1 := upper_sound (d := 6) (by decide) _ _ c4p1Cert

private theorem c4p1Lower : 3≤extremalDegree 4 := by
  apply checked_lower (d := 6) (ε := 1) (M := 4) (b := 1) (B := 14)
    (by decide) (by decide) (by decide) (by decide) c4p1
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c4p1Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

theorem cap_4 : extremalDegree 4=4 :=
  le_antisymm (extremal_upper c4p0Upper c4p1Upper (by decide) (by decide)) c4p0Lower

private def c5p0 := cell [[0x2,0x0,0x0],[0x2,0x80,0x0],[0x2,0xa0000080,0x80200000]]

private def c5p0Closed := entry [0x2,0xa0000080,0xa0200000]

private theorem c5p0Cert : upperCheck 6 0 5 2 c5p0 c5p0Closed=true := by decide

private theorem c5p0Upper : CoversAt 0 5 2 := upper_sound (d := 6) (by decide) _ _ c5p0Cert

private theorem c5p0Lower : 4≤extremalDegree 5 := by
  apply checked_lower (d := 6) (ε := 0) (M := 5) (b := 2) (B := 29)
    (by decide) (by decide) (by decide) (by decide) c5p0
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5p0Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

private def c5p1 := cell [[0x4,0x0,0x0],[0x4004,0x4000,0x0],[0x4000040000004004,0x4400000000004000,0x4000040000000000],[0x4400440000004004,0x4400400000004000,0x4400440000000000]]

private def c5p1Closed := entry [0x4400440000004004,0x4400400000004000,0x4400440000000000]

private theorem c5p1Cert : upperCheck 6 1 5 3 c5p1 c5p1Closed=true := by decide

private theorem c5p1Upper : CoversAt 1 5 3 := upper_sound (d := 6) (by decide) _ _ c5p1Cert

private theorem c5p1Lower : 7≤extremalDegree 5 := by
  apply checked_lower (d := 6) (ε := 1) (M := 5) (b := 3) (B := 46)
    (by decide) (by decide) (by decide) (by decide) c5p1
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c5p1Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

theorem cap_5 : extremalDegree 5=7 :=
  le_antisymm (extremal_upper c5p0Upper c5p1Upper (by decide) (by decide)) c5p1Lower

private def c6p0 := cell [[0x2,0x0,0x0,0x0],[0x2,0x80,0x0,0x0],[0x2,0xa0000080,0x80200000,0x0],[0x2,0xa02000002080000000000000a0000080,0x82a000000000000000000000a0200000,0x80200000008002000000000000000000],[0x2,0xa0a00000a080000000000000a0000080,0xa2a00000a000000000000000a0200000,0xa2a00000a08002000000000000000000]]

private def c6p0Closed := entry [0x2,0xa0a00000a080000000000000a0000080,0xa2a00000a000000000000000a0200000,0xa2a00000a08002000000000000000000]

private theorem c6p0Cert : upperCheck 7 0 6 4 c6p0 c6p0Closed=true := by decide

private theorem c6p0Upper : CoversAt 0 6 4 := upper_sound (d := 7) (by decide) _ _ c6p0Cert

private theorem c6p0Lower : 8≤extremalDegree 6 := by
  apply checked_lower (d := 7) (ε := 0) (M := 6) (b := 4) (B := 95)
    (by decide) (by decide) (by decide) (by decide) c6p0
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6p0Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

private def c6p1 := cell [[0x4,0x0,0x0,0x0],[0x4004,0x4000,0x0,0x0],[0x4000040000004004,0x4400000000004000,0x4000040000000000,0x0],[0x4400440000004004,0x4400400000004000,0x4400440000000000,0x0]]

private def c6p1Closed := entry [0x4400440000004004,0x4400400000004000,0x4400440000000000,0x0]

private theorem c6p1Cert : upperCheck 8 1 6 3 c6p1 c6p1Closed=true := by decide

private theorem c6p1Upper : CoversAt 1 6 3 := upper_sound (d := 8) (by decide) _ _ c6p1Cert

private theorem c6p1Lower : 7≤extremalDegree 6 := by
  apply checked_lower (d := 8) (ε := 1) (M := 6) (b := 3) (B := 46)
    (by decide) (by decide) (by decide) (by decide) c6p1
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c6p1Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

theorem cap_6 : extremalDegree 6=8 :=
  le_antisymm (extremal_upper c6p0Upper c6p1Upper (by decide) (by decide)) c6p0Lower

private def c7p0 := cell [[0x2,0x0,0x0,0x0],[0x2,0x80,0x0,0x0],[0x2,0xa0000080,0x80200000,0x0],[0x2,0xa02000002080000000000000a0000080,0x82a000000000000000000000a0200000,0x80200000008002000000000000000000],[0x2,0xa0a00000a080000000000000a0000080,0xa2a00000a000000000000000a0200000,0xa2a00000a08002000000000000000000]]

private def c7p0Closed := entry [0x2,0xa0a00000a080000000000000a0000080,0xa2a00000a000000000000000a0200000,0xa2a00000a08002000000000000000000]

private theorem c7p0Cert : upperCheck 8 0 7 4 c7p0 c7p0Closed=true := by decide

private theorem c7p0Upper : CoversAt 0 7 4 := upper_sound (d := 8) (by decide) _ _ c7p0Cert

private theorem c7p0Lower : 8≤extremalDegree 7 := by
  apply checked_lower (d := 8) (ε := 0) (M := 7) (b := 4) (B := 95)
    (by decide) (by decide) (by decide) (by decide) c7p0
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7p0Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

private def c7p1 := cell [[0x4,0x0,0x0,0x0],[0x4004,0x4000,0x0,0x0],[0x4000040000004004,0x4400000000004000,0x4000040000000000,0x0],[0x4400440000000000400040000004000000000000000000004400440000004004,0x4400040000000000040040000000000000000000000000004400400000004000,0x4004440000000000000000000000000000000000000000004400440000000000,0x4000040000000000000040000004000000000000000000000000000000000000],[0x4404440000000000440040004004000000000000000000004400440000004004,0x4400440000000000440040004000000000000000000000004400400000004000,0x4404440000000000440000000000000000000000000000004400440000000000,0x4404440000000000440040004004000000000000000000000000000000000000]]

private def c7p1Closed := entry [0x4404440000000000440040004004000000000000000000004400440000004004,0x4400440000000000440040004000000000000000000000004400400000004000,0x4404440000000000440040000000000000000000000000004400440000000000,0x4404440000000000440040004004000000000000000000000000000000000000]

private theorem c7p1Cert : upperCheck 8 1 7 4 c7p1 c7p1Closed=true := by decide

private theorem c7p1Upper : CoversAt 1 7 4 := upper_sound (d := 8) (by decide) _ _ c7p1Cert

private theorem c7p1Lower : 9≤extremalDegree 7 := by
  apply checked_lower (d := 8) (ε := 1) (M := 7) (b := 4) (B := 158)
    (by decide) (by decide) (by decide) (by decide) c7p1
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c7p1Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

theorem cap_7 : extremalDegree 7=9 :=
  le_antisymm (extremal_upper c7p0Upper c7p1Upper (by decide) (by decide)) c7p1Lower

private def c8p0 := cell [[0x2,0x0,0x0,0x0,0x0],[0x2,0x80,0x0,0x0,0x0],[0x2,0xa0000080,0x80200000,0x0,0x0],[0x2,0xa02000002080000000000000a0000080,0x82a000000000000000000000a0200000,0x80200000008002000000000000000000,0x0],[0x2,0xa0a02000a0a00000000000000000000080200000a0000000002000800000000000000000000000000000000000000000a0a00000a080000000000000a0000080,0x82a200000280000000000000000000000080000080220000000000000000000000000000000000000000000000000000a2a00000a000000000000000a0200000,0x8020008080a2020000000000000000000000000000000000000000000000000000000000000000000000000000000000a2a00000a08002000000000000000000,0x80200000008002000000000000000000000000008020000000000080000200000000000000000000000000000000000000000000000000000000000000000000],[0x2,0xa0a02080a0a000000000000000000000a0a00000a0000000a02000800000000000000000000000000000000000000000a0a00000a080000000000000a0000080,0xa2a20000a2a200000000000000000000a2a20000a0220000a00000000000000000000000000000000000000000000000a2a00000a000000000000000a0200000,0xa2a20080a0a20200000000000000000080a2000000000000000000000000000000000000000000000000000000000000a2a00000a08002000000000000000000,0xa2a00080a0a20200000000000000000082a00000a0200000a0000080000200000000000000000000000000000000000000000000000000000000000000000000]]

private def c8p0Closed := entry [0x2,0xa0a02080a0a000000000000000000000a0a00000a0000000a02000800000000000000000000000000000000000000000a0a00000a080000000000000a0000080,0xa2a20000a2a200000000000000000000a2a20000a0220000a00000000000000000000000000000000000000000000000a2a00000a000000000000000a0200000,0xa2a22080a2a202000000000000000000a2a20000a0000000000000000000000000000000000000000000000000000000a2a00000a08002000000000000000000,0xa2a22080a2a202000000000000000000a2a20000a0220000a0200080000200000000000000000000000000000000000000000000000000000000000000000000]

private theorem c8p0Cert : upperCheck 9 0 8 5 c8p0 c8p0Closed=true := by decide

private theorem c8p0Upper : CoversAt 0 8 5 := upper_sound (d := 9) (by decide) _ _ c8p0Cert

private theorem c8p0Lower : 10≤extremalDegree 8 := by
  apply checked_lower (d := 9) (ε := 0) (M := 8) (b := 5) (B := 317)
    (by decide) (by decide) (by decide) (by decide) c8p0
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8p0Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

private def c8p1 := cell [[0x4,0x0,0x0,0x0,0x0],[0x4004,0x4000,0x0,0x0,0x0],[0x4000040000004004,0x4400000000004000,0x4000040000000000,0x0,0x0],[0x4400440000000000400040000004000000000000000000004400440000004004,0x4400040000000000040040000000000000000000000000004400400000004000,0x4004440000000000000000000000000000000000000000004400440000000000,0x4000040000000000000040000004000000000000000000000000000000000000,0x0],[0x4404440000000000440040004004000000000000000000004400440000004004,0x4400440000000000440040004000000000000000000000004400400000004000,0x4404440000000000440000000000000000000000000000004400440000000000,0x4404440000000000440040004004000000000000000000000000000000000000,0x0]]

private def c8p1Closed := entry [0x4404440000000000440040004004000000000000000000004400440000004004,0x4400440000000000440040004000000000000000000000004400400000004000,0x4404440000000000440040000000000000000000000000004400440000000000,0x4404440000000000440040004004000000000000000000000000000000000000,0x0]

private theorem c8p1Cert : upperCheck 10 1 8 4 c8p1 c8p1Closed=true := by decide

private theorem c8p1Upper : CoversAt 1 8 4 := upper_sound (d := 10) (by decide) _ _ c8p1Cert

private theorem c8p1Lower : 9≤extremalDegree 8 := by
  apply checked_lower (d := 10) (ε := 1) (M := 8) (b := 4) (B := 158)
    (by decide) (by decide) (by decide) (by decide) c8p1
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c8p1Cert).1).1
  · unfold Has; decide
  · intro _; unfold Has; decide

theorem cap_8 : extremalDegree 8=10 :=
  le_antisymm (extremal_upper c8p0Upper c8p1Upper (by decide) (by decide)) c8p0Lower

end HiddenDegree.Enumeration.Packed.SmallCaps
