import HiddenDegree.CriticalMatching
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic

/-! Spatial weak orders of finitely many critical levels. Ranks use the
interval beginning at zero; equal values receive the same rank. -/
namespace HiddenDegree.CriticalRankWords

theorem real_ranks {n} (v : Fin n → ℝ) :
    ∃ (r : Nat) (f : Fin n → Nat), r≤n ∧
      (∀ k,(∃ i,f i=k) ↔ k<r) ∧
      (∀ i j,f i<f j ↔ v i<v j) ∧ (∀ i j,f i=f j ↔ v i=v j) := by
  classical
  let T := Finset.univ.image v
  let e := T.orderIsoOfFin rfl
  have mem (i) : v i∈T := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let f := fun i => (e.symm ⟨v i,mem i⟩).val
  refine ⟨T.card,f,by simpa [T] using (Finset.card_image_le (f := v) (s := Finset.univ)),?_,?_,?_⟩
  · intro k
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm ⟨v i,mem i⟩).isLt
    · intro hk
      let y := e ⟨k,hk⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp y.property
      have val : (⟨v i,mem i⟩ : T)=y := Subtype.ext hi
      exact ⟨i,by simp [f,val,y]⟩
  · intro i j
    exact e.symm.lt_iff_lt
  · intro i j
    change (e.symm ⟨v i,mem i⟩).val=(e.symm ⟨v j,mem j⟩).val ↔ _
    exact ⟨fun h => congrArg Subtype.val (e.symm.injective (Fin.ext h)),
      fun h => congrArg (fun x : T => (e.symm x).val) (Subtype.ext h)⟩

/-- The list is in reverse spatial order so an extension adds its new
rank at the head. The direction is that of the previous extremum. -/
def step (d m a b : Nat) := if (d+(m-1))%2=0 then a<b else b<a
instance (d m a b : Nat) : Decidable (step d m a b) := by unfold step; split <;> infer_instance

def compatible (d : Nat) : List Nat → Prop
  | [] | [_] => True
  | b::a::rest => step d (rest.length+1) a b ∧ compatible d (a::rest)

def canonical (r : Nat) (xs : List Nat) := ∀ k,k∈xs ↔ k<r

def liftAt (k x : Nat) := if x<k then x else x+1
def lowerAt (k x : Nat) := if x<k then x else x-1

theorem lift_mono (k) : StrictMono (liftAt k) := by
  intro a b ab
  simp only [liftAt]; split_ifs <;> omega

theorem lift_lower {k x} (ne : x≠k) : liftAt k (lowerAt k x)=x := by
  simp only [liftAt,lowerAt]; split_ifs <;> omega

theorem lower_lift (k x) : lowerAt k (liftAt k x)=x := by
  simp only [liftAt,lowerAt]; split_ifs <;> omega

theorem lift_ne (k x) : liftAt k x≠k := by unfold liftAt; split <;> omega

theorem compatible_map (d : Nat) (f : Nat → Nat) (mono : StrictMono f) (xs) :
    compatible d (xs.map f) ↔ compatible d xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons,compatible,List.length_map]
      change (step d (bs.length+1) (f b) (f a) ∧ compatible d ((b::bs).map f)) ↔ _
      rw [ih]
      unfold step; split <;> simp only [mono.lt_iff_lt]

def allowed (d m b : Nat) (rest : List Nat) : Bool :=
  match rest with
  | [] => true
  | a::_ => decide (step d m a b)

theorem allowed_iff (d b : Nat) (rest : List Nat) :
    compatible d (b::rest) ↔ compatible d rest ∧ allowed d rest.length b rest=true := by
  cases rest <;> simp [compatible,allowed,and_comm]

abbrev Word := Nat × List Nat

def extend (d m : Nat) (w : Word) : List Word :=
  let old := ((List.range w.1).map fun k => (w.1,k::w.2))
  let fresh := ((List.range (w.1+1)).map fun k => (w.1+1,k::w.2.map (liftAt k)))
  (old++fresh).filter (fun p => allowed d m p.2.head! p.2.tail)

def words (d : Nat) : Nat → List Word
  | 0 => [(0,[])]
  | m+1 => (words d m).flatMap (extend d m)

private theorem extend_iff (d m r t : Nat) (xs ys : List Nat) :
    (t,ys)∈extend d m (r,xs) ↔
      (∃ k<r,t=r ∧ ys=k::xs ∧ allowed d m k xs=true) ∨
      ∃ k≤r,t=r+1 ∧ ys=k::xs.map (liftAt k) ∧ allowed d m k (xs.map (liftAt k))=true := by
  simp only [extend,List.mem_filter,List.mem_append,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨(⟨k,h,e₁,e₂⟩|⟨k,h,e₁,e₂⟩),pass⟩
    · exact Or.inl ⟨k,h,e₁.symm,e₂.symm,by simpa only [←e₂,List.head!_cons,List.tail_cons] using pass⟩
    · exact Or.inr ⟨k,by omega,e₁.symm,e₂.symm,by simpa only [←e₂,List.head!_cons,List.tail_cons] using pass⟩
  · rintro (⟨k,h,rfl,rfl,pass⟩|⟨k,h,rfl,rfl,pass⟩)
    · exact ⟨Or.inl ⟨k,h,rfl,rfl⟩,pass⟩
    · exact ⟨Or.inr ⟨k,by omega,rfl,rfl⟩,pass⟩

private theorem inserted {r k} {xs : List Nat} (can : canonical r xs) (hk : k≤r) :
    canonical (r+1) (k::xs.map (liftAt k)) := by
  intro a
  simp only [List.mem_cons,List.mem_map]
  constructor
  · rintro (rfl|⟨x,hx,rfl⟩)
    · omega
    · have := (can x).mp hx; unfold liftAt; split <;> omega
  · intro ha
    by_cases diff : a=k
    · exact Or.inl diff
    · refine Or.inr ⟨lowerAt k a,(can _).mpr ?_,lift_lower diff⟩
      unfold lowerAt; split <;> omega

/-- Exhaustiveness and soundness for all lengths, including ties at
nonconsecutive extrema and the empty degree-one profile. -/
theorem words_iff (d m r : Nat) (xs : List Nat) : (r,xs)∈words d m ↔
    xs.length=m ∧ canonical r xs ∧ compatible d xs := by
  induction m generalizing r xs with
  | zero =>
    simp only [words,List.mem_singleton,Prod.mk.injEq,List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl,rfl⟩
      simp [canonical,compatible]
    · rintro ⟨rfl,h,_⟩
      have z := h 0
      simp at z
      exact ⟨by omega,rfl⟩
  | succ m ih =>
    rw [words,List.mem_flatMap]
    constructor
    · rintro ⟨⟨s,ys⟩,parent,child⟩
      obtain ⟨len,can,alt⟩ := (ih ..).mp parent
      rcases (extend_iff ..).mp child with ⟨k,hk,rfl,rfl,ok⟩|⟨k,hk,rfl,rfl,ok⟩
      · refine ⟨by simp [len],fun a => ?_,(allowed_iff ..).mpr ⟨alt,by simpa only [len] using ok⟩⟩
        simp only [List.mem_cons,can a]; omega
      · have alt' := (compatible_map d _ (lift_mono k) ys).mpr alt
        exact ⟨by simp [len],inserted can hk,(allowed_iff ..).mpr ⟨alt',by simpa only [List.length_map,len] using ok⟩⟩
    · rintro ⟨len,can,alt⟩
      cases xs with
      | nil => simp at len
      | cons k ys =>
        have ln : ys.length=m := by simpa using len
        obtain ⟨validTail,pass⟩ := (allowed_iff ..).mp alt
        have kr := (can k).mp List.mem_cons_self
        by_cases present : k∈ys
        · have full : canonical r ys := fun a => by
            have h := can a
            simp only [List.mem_cons] at h
            grind
          exact ⟨(r,ys),(ih ..).mpr ⟨ln,full,validTail⟩,(extend_iff ..).mpr
            (Or.inl ⟨k,kr,rfl,rfl,by simpa only [ln] using pass⟩)⟩
        · let zs := ys.map (lowerAt k)
          have inv : zs.map (liftAt k)=ys := by
            change (ys.map (lowerAt k)).map (liftAt k)=ys
            rw [List.map_map]
            calc
              _ = ys.map id := by
                apply List.map_congr_left
                intro a ha
                change liftAt k (lowerAt k a)=a
                exact lift_lower (k := k) (x := a) (fun e => present (e ▸ ha))
              _ = ys := List.map_id ys
          have full : canonical (r-1) zs := by
            intro a
            change a∈ys.map (lowerAt k) ↔ _
            rw [List.mem_map]
            constructor
            · rintro ⟨b,hb,rfl⟩
              have bound := (can b).mp (List.mem_cons_of_mem k hb)
              have ne : b≠k := fun e => present (e ▸ hb)
              unfold lowerAt; split <;> omega
            · intro ha
              have bound : liftAt k a<r := by unfold liftAt; split <;> omega
              have mem := (can _).mpr bound
              exact ⟨_,(List.mem_cons.mp mem).resolve_left (lift_ne k a),lower_lift ..⟩
          refine ⟨(r-1,zs),(ih ..).mpr ⟨by simp [zs,ln],full,(compatible_map d _ (lift_mono k) zs).mp (inv ▸ validTail)⟩,?_⟩
          exact (extend_iff ..).mpr (Or.inr ⟨k,by omega,by omega,by rw [inv],by simpa only [inv,ln] using pass⟩)

end HiddenDegree.CriticalRankWords
