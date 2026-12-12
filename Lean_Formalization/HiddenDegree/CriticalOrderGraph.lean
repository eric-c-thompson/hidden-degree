import HiddenDegree.SpectrumCounts
namespace HiddenDegree.CriticalOrderGraph
open Walk WalkRealization PolynomialFibers Enumeration Enumeration.Projected

def table (M D ε : Nat) : Finset Nat :=
  (((List.range D).flatMap (fun t => states ε M (initial ε) t)).filterMap fun s =>
    if s.height=1-ε ∧ 1+s.cost≤D then some s.mask else none).toFinset

theorem mem_table {M D ε B : Nat} : B∈table M D ε ↔
    ∃ t<D,∃ s∈states ε M (initial ε) t,s.height=1-ε ∧ 1+s.cost≤D ∧ s.mask=B := by
  simp only [table,List.mem_toFinset,List.mem_filterMap,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨s,⟨t,ht,hs⟩,found⟩
    split at found
    · obtain ⟨height,cost⟩ := ‹_ ∧ _›
      exact ⟨t,ht,s,hs,height,cost,Option.some.inj found⟩
    · contradiction
  · rintro ⟨t,ht,s,hs,hh,cost,rfl⟩
    exact ⟨s,⟨t,ht,hs⟩,if_pos ⟨hh,cost⟩⟩

private theorem steps_le_cost {ε M h xs} (legal : Legal ε M h xs) : xs.length≤Walk.length h xs := by
  induction xs generalizing h with
  | nil => simp [Walk.length]
  | cons a xs ih =>
    have bound := ih legal.2
    have diff := legal.1.2.1
    simp only [List.length_cons,Walk.length,distance]; omega

theorem sound {M D ε B} (he : ε≤1) (init : ε≤M) (mem : B∈table M D ε) :
    ∃ S : Finset Nat, ∃ h : Realizable S, minimumDegree S h≤D ∧ supportMask S=B ∧ parityOf S=ε := by
  obtain ⟨t,_,s,hs,hh,cost,rfl⟩ := mem_table.mp mem
  obtain ⟨xs,hx,legal,same⟩ := (states_iff ..).mp hs
  have dest : endpoint 0 xs=1-ε := by
    change endpoint (initial ε).height xs=1-ε
    rw [←follow_endpoint ε (initial ε) xs,same,hh]
  have w : Within ε M (upward 0 xs) (1-ε) s.mask := ⟨xs,legal,dest,by rw [same],le_rfl⟩
  obtain ⟨S,h,cap,par,spec⟩ := Packed.spectrum_of_terminal he init w
  have occurs : 1+s.cost∈terminalCosts M S := by
    unfold terminalCosts
    simp only [Set.mem_setOf_eq,par]
    exact ⟨t,s,hs,hh,rfl,spec⟩
  exact ⟨S,h,((minimum_terminal h cap).2 occurs).trans cost,
    Nat.eq_of_testBit_eq (fun a => Bool.eq_iff_iff.mpr ((support_bit S a).trans (spec a).symm)),par⟩

theorem complete {M D S} (h : Realizable S) (within : minimumDegree S h≤D) (upper : D≤M) :
    supportMask S∈table M D (parityOf S) := by
  have cap (a) (ha : a∈S) := (label_le_minimumDegree h ha).trans (within.trans upper)
  obtain ⟨t,s,hs,hh,hc,mask⟩ := (minimum_terminal h cap).1
  obtain ⟨xs,len,legal,state⟩ := (states_iff ..).mp hs
  have bound : xs.length≤Walk.length 0 xs := steps_le_cost legal
  have cost := follow_cost (parityOf S) (initial (parityOf S)) xs
  rw [state] at cost
  change s.cost=0+Walk.length 0 xs at cost
  exact mem_table.mpr ⟨t,by omega,s,hs,hh,by omega,Nat.eq_of_testBit_eq
    (fun a => Bool.eq_iff_iff.mpr ((mask a).trans (support_bit S a).symm))⟩

def allMasks (M D : Nat) := table M D 0 ∪ table M D 1

theorem polynomial_iff {M D : Nat} (pos : 0<M) (upper : D≤M) (S : Finset Nat) :
    supportMask S∈allMasks M D ↔ ∃ h : Realizable S,minimumDegree S h≤D := by
  refine ⟨?_,?_⟩
  · intro mem
    have get {e : Nat} (he : e≤1) (hm : supportMask S∈table M D e) : ∃ h : Realizable S,minimumDegree S h≤D := by
      obtain ⟨T,real,bound,eq,_⟩ := sound he (by omega) hm
      have sets : T=S := by
        ext a
        rw [←support_bit T a,←support_bit S a,eq]
      subst T; exact ⟨real,bound⟩
    rcases Finset.mem_union.mp mem with m|m
    · exact get (by decide) m
    · exact get le_rfl m
  · rintro ⟨h,b⟩
    have included := complete h b upper
    unfold parityOf at included
    split at included
    · exact Finset.mem_union_left _ included
    · exact Finset.mem_union_right _ included

end HiddenDegree.CriticalOrderGraph
