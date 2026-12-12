import HiddenDegree.LadderSixRows

namespace HiddenDegree.SmallLadderDegrees
open LadderHeights LadderDistance LadderCertificateBounds LadderEntry EvenShadow Walk
open PolynomialFibers PolynomialBounds PolynomialConsequences ExtremalWitnesses
open private Wanted Wanted.mk fingerprint checker potential checker_sound fingerprint_congr from HiddenDegree.ExtremalWitnesses

def oddCertificate (a : List Nat) (p q r s bound : Nat) (table : Nat → List Nat) : Bool :=
  let marks : Wanted := Wanted.mk p q r s
  checker a 0 marks (potential table) && decide (bound ≤ potential table 0 (fingerprint marks a))

theorem odd_lower {A a : List Nat} (hr : OddWalkRealizable A) (same : A.toFinset=a.toFinset)
    {p q r s bound} {table} (ok : oddCertificate a p q r s bound table=true) :
    1+bound ≤ minimumDegree (actualOddLabels A) (odd_spectrum_realizable hr) := by
  rw [odd_minimum_degree hr]
  obtain ⟨ks,adm,cost,emits⟩ := CollapseComparison.minimum_attained hr
  have full (n) : n∈emissions 0 0 ks ↔ n∈a := by
    rw [emits]
    exact List.mem_toFinset.symm.trans (same ▸ List.mem_toFinset)
  obtain ⟨checks,bill⟩ := Bool.and_eq_true_iff.mp ok
  have low := checker_sound checks 0 ks adm (fun n => (full n).mp) (fun _ _ => Or.inl rfl)
  rw [fingerprint_congr full] at low
  have := Nat.le_trans (of_decide_eq_true bill) low
  omega

theorem even_lower {E : Finset Nat} (hr : Realizable E) (hz : 0∈E) {a : List Nat}
    (same : E=a.toFinset) {p q r s bound} {table} (ok : evenCertificate a p q r s bound table=true) :
    1+bound ≤ minimumDegree E hr := by
  obtain ⟨xs,adm,emits,le⟩ := PolynomialSweep.minimumDegree_walk hr
  rw [if_pos hz] at adm emits
  have full (k) : k∈emissions 0 0 xs ↔ k∈a := (emits k).trans (same ▸ List.mem_toFinset)
  have := evenCertificate_sound ok adm full
  omega

def labelSet (v : Nat → Nat) (n : Nat) :=
  insert 4 (((intended v n).image (2*·)) ∪ ((Finset.range n).image (fun i => v i+v (i+1))))

theorem label_eq (v : Nat → Nat) (n : Nat) : (labels v n).toFinset=labelSet v n := by
  simp [labels,labelSet]

def evenSet (v : Nat → Nat) (n : Nat) :=
  insert 0 (insert (1+v n) ((labelSet v n).image (2+·)))

theorem even_eq (v : Nat → Nat) (n : Nat) : augmentedSpectrum (labels v n) (v n)=evenSet v n := by
  ext a
  rw [mem_augmented]
  simp only [evenSet,Finset.mem_insert,Finset.mem_image,← label_eq,List.mem_toFinset]

def Triple {n H : Nat} (C : Centers n H) (od ev : Nat) (delta : ℤ) : Prop :=
  let h := realizable C
  let reach := center_reached C (Nat.le_refl n)
  minimumDegree (actualOddLabels (labels C.v n)) (odd_spectrum_realizable h)=od ∧
    minimumDegree (augmentedSpectrum (labels C.v n) (C.v n)) (augment_accessible h reach).2=ev ∧
    PositiveDefect.defect h reach=delta

theorem assemble {n H : Nat} (C : Centers n H) {a b : List Nat} {od ev : Nat} {delta : ℤ}
    (sa : labelSet C.v n=a.toFinset) (sb : evenSet C.v n=b.toFinset)
    {p q r s t u v w : Nat} {ot et : Nat → List Nat}
    (co : oddCertificate a p q r s (od-1) ot=true)
    (ce : evenCertificate b t u v w (ev-1) et=true)
    (ob : 1+2*GridBands.length C.v n+8≤od)
    (eb : od+1+C.v n+GridBands.length C.v n≤ev)
    (diff : (ev:ℤ)-(od:ℤ)-1=delta) : Triple C od ev delta := by
  let h := realizable C
  let reach := center_reached C (Nat.le_refl n)
  let E := augmentedSpectrum (labels C.v n) (C.v n)
  let he := (augment_accessible h reach).2
  have o := odd_lower h ((label_eq ..).trans sa) co
  have e := even_lower he (Finset.mem_insert_self ..) ((even_eq ..).trans sb) ce
  have bound := degree_upper C
  have app := augmented_degree_upper h reach
  rw [exact_distance C] at app
  have odEq : minimumDegree (actualOddLabels (labels C.v n)) (odd_spectrum_realizable h)=od := by omega
  have evEq : minimumDegree E he=ev := by
    dsimp only [E,he]
    omega
  exact ⟨odEq,evEq,by unfold PositiveDefect.defect; rw [odEq,evEq]; exact diff⟩

end HiddenDegree.SmallLadderDegrees
