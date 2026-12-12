import HiddenDegree.CriticalRankWords
import HiddenDegree.CriticalOrderGraph
namespace HiddenDegree.CriticalRankWords
open PolynomialFibers Enumeration.Projected

/-- Sum of the signs of those spatial extrema on level k. The first
extremum of an even-degree positive-leading profile is a minimum. -/
def jump (d k : Nat) : Nat → List Nat → ℤ
  | _,[] => 0
  | j,x::xs => (if x=k then (if (j+d)%2=0 then 1 else -1) else 0)+jump d k (j+1) xs

def sweep (d : Nat) (xs : List Nat) : List Nat → ℤ → List ℤ
  | [],regular => [regular]
  | k::ks,regular =>
      let delta := jump d k 0 xs
      regular :: (regular+delta) :: sweep d xs ks (regular+2*delta)

def counts (d r : Nat) (reversed : List Nat) : List ℤ :=
  sweep d reversed.reverse (List.range r) (d%2 : Nat)

/-- Invalid counts receive a distinct address. A successful comparison
with a table of nine-bit masks thereby proves that every signed count
lay between zero and eight before conversion to a natural number. -/
def encodeCounts : List ℤ → Nat
  | [] => 0
  | z::zs => (if 0≤z ∧ z≤8 then 2^z.toNat else 512) ||| encodeCounts zs

theorem encoded_bit (zs : List ℤ) (a : Nat) : (encodeCounts zs).testBit a=true ↔
    (∃ z∈zs,0≤z ∧ z≤8 ∧ z.toNat=a) ∨ (a=9 ∧ ∃ z∈zs,¬(0≤z ∧ z≤8)) := by
  induction zs with
  | nil => simp [encodeCounts]
  | cons z zs ih =>
    rw [encodeCounts,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [List.exists_mem_cons_iff]
    by_cases h : 0≤z ∧ z≤8
    · simp only [if_true,Nat.testBit_two_pow,decide_eq_true_eq,h.1,h.2,
        true_and,not_true,false_or,or_assoc]
    · have bad : ¬(0≤z ∧ z≤8 ∧ z.toNat=a) := fun hz => h ⟨hz.1,hz.2.1⟩
      simp only [if_false,show (512:Nat)=2^9 by decide,Nat.testBit_two_pow,
        decide_eq_true_eq,bad,false_or,h,not_false_eq_true,true_or,and_true]
      rw [show (9=a) ↔ a=9 from eq_comm,or_left_comm]
      exact or_congr Iff.rfl ⟨fun h' => h'.elim id And.left,Or.inl⟩

theorem bounded_of_code {zs : List ℤ} (h : encodeCounts zs<512) : ∀ z∈zs,0≤z ∧ z≤8 := by
  intro z hz
  by_contra bad
  have bit := (encoded_bit zs 9).mpr (Or.inr ⟨rfl,z,hz,bad⟩)
  have := Nat.ge_two_pow_of_testBit bit
  omega

def wordCode (d : Nat) (w : Word) := encodeCounts (counts d w.1 w.2)
def spatialMasks (d : Nat) := ((words d (d-1)).map (wordCode d)).toFinset
def through (D : Nat) := (Finset.range D).biUnion (fun k => spatialMasks (k+1))

theorem through_succ (d : Nat) : through (d+1)=through d ∪ spatialMasks (d+1) := by
  ext b
  simp only [through,Finset.mem_biUnion,Finset.mem_range,Finset.mem_union]
  constructor
  · rintro ⟨k,hk,mem⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
    · exact Or.inl ⟨k,lt,mem⟩
    · exact Or.inr mem
  · rintro (⟨k,hk,mem⟩|mem)
    · exact ⟨k,by omega,mem⟩
    · exact ⟨d,by omega,mem⟩

theorem mem_direct {D B} : B∈through D ↔
    ∃ d,0<d ∧ d≤D ∧ ∃ r xs, xs.length=d-1 ∧ canonical r xs ∧ compatible d xs ∧
      encodeCounts (counts d r xs)=B := by
  simp only [through,Finset.mem_biUnion,Finset.mem_range,spatialMasks,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨k,hk,⟨r,xs⟩,member,code⟩
    obtain ⟨len,can,alt⟩ := (words_iff ..).mp member
    exact ⟨k+1,by omega,by omega,r,xs,len,can,alt,code⟩
  · rintro ⟨d,hp,hd,r,xs,len,can,alt,code⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    exact ⟨k,by omega,(r,xs),(words_iff ..).mpr ⟨len,can,alt⟩,code⟩

theorem all_bounded {D} (bound : ∀ B∈through D,B<512) {d r xs}
    (hp : 0<d) (hd : d≤D) (len : xs.length=d-1) (can : canonical r xs) (alt : compatible d xs) :
    ∀ z∈counts d r xs,0≤z ∧ z≤8 :=
  bounded_of_code (bound _ (mem_direct.mpr ⟨d,hp,hd,r,xs,len,can,alt,rfl⟩))

/-- This is the mathematical interpretation of a finite table comparison.
The bound on the degree applies to the actual minimum of each realizable
real-polynomial spectrum, including supports absent from both searches. -/
theorem comparison {D} (hd : D≤8) (agree : through D=CriticalOrderGraph.allMasks 8 D)
    (S : Finset Nat) :
    (∃ d,0<d ∧ d≤D ∧ ∃ r xs, xs.length=d-1 ∧ canonical r xs ∧ compatible d xs ∧
      encodeCounts (counts d r xs)=supportMask S) ↔
      ∃ h : Realizable S,minimumDegree S h≤D := by
  rw [←mem_direct,agree,CriticalOrderGraph.polynomial_iff (by decide) hd]

end HiddenDegree.CriticalRankWords
