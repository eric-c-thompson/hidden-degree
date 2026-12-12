import HiddenDegree.PolynomialConsequences
import Batteries.Tactic.OpenPrivate

namespace HiddenDegree.CollapseFamily
open Walk FigureTwo CollapseComparison PolynomialConsequences
open private Route coreLane rowLane edgeLane length_append mem_enlarged from HiddenDegree.CollapseFamily

private theorem end_le (h : Nat) (ks : List Nat) : endpoint h ks≤h+length h ks := by
  induction ks generalizing h with
  | nil => simp [length,endpoint]
  | cons k ks ih =>
    simp only [endpoint,length,distance]
    have := ih k
    omega

private theorem rising {q h : Nat} (ks : List Nat) (ok : Valid (enlarged q) h ks)
    (cost : h+length h ks=endpoint h ks) (start : h≠2) : 2∉ks := by
  induction ks generalizing h with
  | nil => simp
  | cons k ks ih =>
    have bound := end_le k ks
    simp only [length,distance,endpoint] at cost
    have event := (mem_enlarged (h+k) q).mp (ok _ (by simp [emissions]))
    have safe : k≠2 := by omega
    have rest := ih (h := k) (fun n hn => ok _ (by simp [emissions,hn])) (by omega) safe
    simp [rest,Ne.symm safe]

private theorem falling {q h : Nat} (ks : List Nat) (ok : Valid (enlarged q) h ks)
    (cost : length h ks=h) (endAt : endpoint h ks=0) : 2∉h::ks := by
  induction ks generalizing h with
  | nil => change h=0 at endAt; simp [endAt]
  | cons k ks ih =>
    change endpoint k ks=0 at endAt
    have bound := start_le_cost_end k ks
    simp only [length,distance] at cost
    have event := (mem_enlarged (h+k) q).mp (ok _ (by simp [emissions]))
    have rest := ih (h := k) (fun n hn => ok _ (by simp [emissions,hn])) (by omega) endAt
    have safe : k≠2 := by intro e; exact rest (by simp [e])
    have formal := (mem_enlarged (2*k) q).mp (ok _ (by
      have z : 2*k∈emissions 0 k ks := by simpa using vertex_emission 0 k ks
      simp [emissions,z]))
    have hs : h≠2 := by omega
    exact fun t => (List.mem_cons.mp t).elim (fun e => hs e.symm) rest

private def Excursion (q cost : Nat) (P : Nat → Prop) (xs : List Nat) :=
  endpoint 0 xs=0 ∧ length 0 xs=cost ∧ Valid (enlarged q) 0 xs ∧
  (∀ n,P n → n∈emissions 0 0 xs) ∧ 2∉xs

private theorem excursion {q top : Nat} {P Q : Nat → Prop}
    (up : Route (enlarged q) 0 top (top-0) P) (down : Route (enlarged q) top 0 (top-0) Q) :
    ∃ xs,Excursion q (2*top) (fun n => P n ∨ Q n) xs := by
  obtain ⟨u,ue,ul,uv,uc⟩ := up
  obtain ⟨d,de,dl,dv,dc⟩ := down
  have ur := rising u uv (by omega) (by decide)
  have dr := falling d dv (by omega) de
  refine ⟨u++d,by rwa [endpoint_append,ue],by rw [length_append,ue]; omega,
    valid_append uv (by rwa [ue]),?_,?_⟩
  · intro n h
    rw [mem_emissions_append,ue]
    exact h.imp (uc n) (dc n)
  · exact fun h => (List.mem_append.mp h).elim ur (fun mem => dr (List.mem_cons_of_mem _ mem))

private theorem append_excursion {q c d P Q xs ys}
    (a : Excursion q c P xs) (b : Excursion q d Q ys) :
    Excursion q (c+d) (fun n => P n ∨ Q n) (xs++ys) := by
  obtain ⟨ea,la,va,ca,na⟩ := a
  obtain ⟨eb,lb,vb,cb,nb⟩ := b
  refine ⟨by rwa [endpoint_append,ea],by rw [length_append,ea,la,lb],
    valid_append va (by rwa [ea]),?_,by simp [na,nb]⟩
  intro n hn
  rw [mem_emissions_append,ea]
  exact hn.imp (ca n) (cb n)

/-- A single witness records all three trips and excludes the optional
formal height two even at intermediate times. -/
theorem three_excursions {q : Nat} (hq : 2≤q) :
    ∃ tip old fresh : List Nat, length 0 tip=10 ∧ length 0 old=32*q ∧ length 0 fresh=2*(16*q-4) ∧
      endpoint 0 tip=0 ∧ endpoint 0 old=0 ∧ endpoint 0 fresh=0 ∧
      2∉tip++(old++fresh) ∧ OddAdmissible (tip++(old++fresh)) ∧
      (∀ n,n∈emissions 0 0 (tip++(old++fresh)) ↔ n∈enlarged q) := by
  have coreA := coreLane q 8 ((q-1)/2) (Or.inl rfl) (by omega)
  have coreB := coreLane q 24 ((q-2)/2) (Or.inr rfl) (by omega)
  have rowA := rowLane q 4 hq (Or.inl rfl)
  have rowB := rowLane q 12 hq (Or.inr rfl)
  have tip := edgeLane (show 0 ≤ 5 by omega) ((mem_enlarged _ q).mpr (by omega))
    ((mem_enlarged _ q).mpr (by omega)) ((mem_enlarged _ q).mpr (by omega))
  obtain ⟨u,U⟩ := excursion tip.1 tip.2
  obtain ⟨v,V⟩ := excursion coreA.1 coreB.2
  obtain ⟨w,W⟩ := excursion rowA.1 rowB.2
  obtain ⟨hend,_,hvalid,hcover,avoids⟩ := append_excursion U (append_excursion V W)
  refine ⟨u,v,w,U.2.1,by have := V.2.1; omega,W.2.1,U.1,V.1,W.1,avoids,hend,
    fun n => ⟨hvalid n,?_⟩⟩
  intro hn
  apply hcover n
  rcases (mem_enlarged n q).mp hn with h | h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl (by omega))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (by omega))))
  · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl h))))
  · apply Or.inr ∘ Or.inl
    by_cases e : n%64 = 16
    · exact Or.inl (Or.inr (Or.inr ⟨n/64, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n/64, by omega, by omega⟩))
  · apply Or.inr ∘ Or.inr
    by_cases e : n%32 = 8
    · exact Or.inl (Or.inr ⟨n/32, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨n/32, by omega, by omega⟩)

theorem even_entry_maximum {q : Nat} (hq : 0<q) : (entrySpectrum q).sup id=32*q+2 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    simp only [entrySpectrum,Finset.mem_insert,List.mem_toFinset,List.mem_map] at hn
    rcases hn with h|h|⟨a,ha,eq⟩
    · exact h.trans_le (by omega)
    · exact h.trans_le (by omega)
    · have := (mem_original ..).mp ha
      change n≤_
      omega
  · have h : 32*q+2∈entrySpectrum q := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨32*q,(mem_original ..).mpr (by omega),by omega⟩)))
    exact Finset.le_sup (f := id) h

end HiddenDegree.CollapseFamily
