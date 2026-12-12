import HiddenDegree.InterlacedPath
namespace HiddenDegree.InterlacedSums
open Walk PathCoverTravel EvenShadow LadderEntry CompulsoryEntryTravel PolynomialFibers PolynomialBounds
open PolynomialConsequences PositiveDefect
noncomputable section

theorem positive (n : Nat) : 0<u n := by
  have q : 0<Q n := Nat.pow_pos (by decide) ..
  unfold u high; omega

theorem unchanged {n} (hn : 2≤n) : Unchanged (A n) (augmentedSpectrum (A n) (u n)) := by
  have ev := high_even n (n-1)
  change u n%2=0 at ev
  have pos := positive n
  have doubles {x} : 2*x∈translated (augmentedSpectrum (A n) (u n)) ↔ 2*x∈A n := by
    rw [translated_augmented _ pos]
    have diff : 2*x≠u n-1 := by omega
    simp [diff]
  refine ⟨fun x => ⟨?_,fun r => r.mono (fun s hs => (translated_augmented _ pos s).mpr (Or.inl hs))⟩,?_⟩
  · intro r
    induction r with
    | refl h => exact .refl (doubles.mp h)
    | @step a b path fb ne edge ih =>
      have old := doubles.mp fb
      rcases (translated_augmented _ pos _).mp edge with s|e
      · exact .step ih old ne s
      · exact (entry_excluded (Or.inl ((component hn).mp ih)) ((formal hn).mp old) _ e).elim
  · intro x y rx ry _
    rw [translated_augmented _ pos]
    simp [entry_excluded (Or.inl ((component hn).mp rx)) (Or.inl ((component hn).mp ry)) (n-1),u]

theorem fresh {n} (hn : 2≤n) {a} (ha : a∈A n) : 2+a≠1+u n := by
  obtain ⟨x,y,hx,hy,sum⟩ := represents hn ha
  have no := entry_excluded (Or.inl hx) (Or.inl hy) (n-1)
  change x+y≠u n-1 at no
  omega

theorem realizable {n} (_ : 2≤n) : OddWalkRealizable (A n) := PathCoverTravel.real (origin n)
theorem entry_reachable {n} (hn : 2≤n) : Reaches (A n) 0 (u n) :=
  (component hn).mpr (Or.inr ⟨n-1,by omega,rfl⟩)

theorem forced {n} (hn : 2≤n) {w} :
    Viable (augmentedSpectrum (A n) (u n)) w ↔ w=u n := by
  have hr := realizable hn
  let E := augmentedSpectrum (A n) (u n)
  constructor
  · intro viable
    have eq := (entry_data viable).2.2
    change E=augmentedSpectrum (internal E) w at eq
    have mem : 1+u n∈E := (mem_augmented ..).mpr (Or.inr (Or.inl rfl))
    rw [eq] at mem
    rcases (mem_augmented ..).mp mem with zero|e|⟨a,ha,added⟩
    · omega
    · omega
    · exact (fresh hn ((internal_labels hr (unchanged hn) a).mp ha) added).elim
  · rintro rfl
    exact (augment_accessible hr (entry_reachable hn)).1

def L (n : Nat) := GridBands.length (z n) (last n)

theorem degrees {n} (hn : 2≤n) :
    minimumDegree _ (odd_spectrum_realizable (realizable hn))=1+2*L n ∧
    minimumDegree _ (augment_accessible (realizable hn) (entry_reachable hn)).2=2+u n+L n ∧
    defect (realizable hn) (entry_reachable hn)=(u n : ℤ)-L n := by
  have odd := PathCoverTravel.odd_exact (path hn)
  change minimumDegree _ (odd_spectrum_realizable (realizable hn))=1+2*L n at odd
  have travel := PathCoverTravel.open_exact (path hn)
  rw [terminal_eq hn] at travel
  have even := minimum_open (realizable hn) (entry_reachable hn) (unchanged hn)
    (fun _ h => (forced hn).mp h) (fun _ ha => fresh hn ha)
  change sInf (openCosts (A n) (u n))=L n at travel
  rw [travel] at even
  refine ⟨odd,even,?_⟩
  unfold defect
  rw [even,odd]
  push_cast
  dsimp [L]
  ring
end
end HiddenDegree.InterlacedSums
