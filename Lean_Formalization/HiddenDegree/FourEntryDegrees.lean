import HiddenDegree.FourEntryFamily
import HiddenDegree.SmallLadderDegrees

namespace HiddenDegree.FourEntryFamily
open Walk CompulsoryEntryTravel EvenShadow PolynomialFibers PolynomialBounds PolynomialConsequences ExtremalWitnesses
open private Wanted Wanted.mk Flags index fingerprint checker checker_sound from HiddenDegree.ExtremalWitnesses
open private fingerprint_congr from HiddenDegree.ExtremalWitnesses

private def costs : Nat → List Nat
  | 0 => [0,10,42,52]
  | 2 => [14,24,28,38]
  | 4 => [4,14,46,56]
  | 5 => [99,5,99,47]
  | 8 => [8,18,34,44]
  | 9 => [99,99,21,31]
  | _ => []

private def wanted : Wanted := Wanted.mk 5 18 5 18
private def pot (x : Nat) (s : Flags) := (costs x)[index s % 4]?.getD 0

private theorem checks : checker (A 1) 0 wanted pot=true := by decide +kernel

private theorem lower_one {x : Nat} {xs : List Nat} (ends : endpoint x xs=0)
    (full : ∀ a, a∈emissions 0 x xs ↔ a∈A 1) :
    pot x (fingerprint wanted (A 1)) ≤ Walk.length x xs := by
  have h := checker_sound checks x xs ends (fun a ha => (full a).mp ha) (fun _ _ => Or.inl rfl)
  rw [fingerprint_congr full] at h
  exact h

private theorem scaled (t : Nat) : Dilation.scale t (A 1)=A t := by simp [A,Dilation.scale,Nat.mul_comm]

private theorem unscale {t h : Nat} (pos : 0<t) {xs : List Nat} (ends : endpoint (t*h) xs=0)
    (full : ∀ a, a∈emissions 0 (t*h) xs ↔ a∈A t) :
    ∃ ys, endpoint h ys=0 ∧ (∀ a,a∈emissions 0 h ys ↔ a∈A 1) ∧
      Walk.length (t*h) xs=t*Walk.length h ys := by
  have every := Dilation.scaled_vertices (dvd_mul_right t h) xs (by
    intro a ha
    have hit := (full a).mp ha
    rw [← scaled t] at hit
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hit
    exact dvd_mul_right ..)
  let ys := xs.map (·/t)
  have back : Dilation.scale t ys=xs := by
    unfold ys Dilation.scale
    rw [List.map_map]
    calc _ = xs.map id := List.map_congr_left fun x hx =>
          Nat.mul_div_cancel' (every x (List.mem_cons_of_mem _ hx))
         _ = _ := List.map_id _
  have stop := Dilation.endpoint_scale t h ys
  rw [back,ends] at stop
  have zero := Nat.mul_eq_zero.mp stop.symm
  refine ⟨ys,zero.resolve_left (Nat.ne_of_gt pos),?_, back ▸ Dilation.length_scale t h ys⟩
  intro a
  have ha := full (t*a)
  rw [← back,Dilation.emissions_scale,← scaled] at ha
  simpa [Dilation.scale,Nat.ne_of_gt pos] using ha

theorem odd_minimum (t : Nat) (pos : 0<t) :
    minimumDegree _ (odd_spectrum_realizable (odd_real t))=52*t+1 := by
  rw [odd_minimum_degree (odd_real t)]
  apply le_antisymm
  · have witness : 1+Walk.length 0 (visit t)∈CollapseComparison.walkCosts (A t) :=
      ⟨visit t,rfl,rfl,odd_support t⟩
    have cost : 1+Walk.length 0 (visit t)=52*t+1 := by simp [visit,Walk.length,distance]; omega
    exact (Nat.sInf_le witness).trans_eq cost
  · obtain ⟨xs,h,p,full⟩ := CollapseComparison.minimum_attained (odd_real t)
    obtain ⟨ys,ends,supp,price⟩ := unscale (h := 0) pos (by simpa using h) (by simpa using full)
    have lo := lower_one ends supp
    change 52≤Walk.length 0 ys at lo
    have bound := Nat.mul_le_mul_left t lo
    simp only [Nat.mul_zero] at price
    rw [Nat.mul_comm t 52] at bound
    omega

def reached_four {t} (odd : t%2=1) : Reaches (A t) 0 (4*t) := (component odd).mpr (by simp [V])

theorem open_minimum (t : Nat) (pos : 0<t) : sInf (openCosts (A t) (4*t))=56*t := by
  have cover : ∀ a,a∈emissions 0 (4*t) (0::visit t) ↔ a∈A t := by
    intro a
    simp only [emissions,Nat.zero_add,Nat.add_zero,List.mem_cons,odd_support]
    have h : 2*(4*t)∈A t := by simp [A]; omega
    have k : 4*t∈A t := by simp [A]
    grind
  have bill : Walk.length (4*t) (0::visit t)=56*t := by simp [visit,Walk.length,distance]; omega
  have witness : 56*t∈openCosts (A t) (4*t) := ⟨0::visit t,rfl,cover,bill⟩
  apply le_antisymm (Nat.sInf_le witness)
  obtain ⟨xs,ends,supp,price⟩ := Nat.sInf_mem (s := openCosts (A t) (4*t)) ⟨_,witness⟩
  rw [Nat.mul_comm 4 t] at ends supp price
  obtain ⟨ys,term,full,cost⟩ := unscale pos ends supp
  have lo := lower_one term full
  change 56≤Walk.length 4 ys at lo
  have h := Nat.mul_le_mul_left t lo
  rw [Nat.mul_comm t 56] at h
  simpa only [Nat.mul_comm 4 t] using h.trans_eq (cost.symm.trans price)

theorem degrees (t : Nat) (odd : t%2=1) :
    minimumDegree _ (odd_spectrum_realizable (odd_real t))=52*t+1 ∧
    minimumDegree _ (augment_accessible (odd_real t) (reached_four odd)).2=60*t+2 ∧
    PositiveDefect.defect (odd_real t) (reached_four odd)=8*(t:ℤ) := by
  have o := odd_minimum t (by omega)
  have e := minimum_open (odd_real t) (reached_four odd) (unchanged odd) (fun _ => (forced odd).mp) (fresh odd)
  rw [open_minimum t (by omega)] at e
  refine ⟨o,by omega,?_⟩
  unfold PositiveDefect.defect
  omega

end HiddenDegree.FourEntryFamily
