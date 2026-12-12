import HiddenDegree.BranchProfile

namespace HiddenDegree.ContinuousBranches
open Set BranchProfile
noncomputable section

def DivergentTails (f : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ A : ℝ, ∀ x : ℝ, A ≤ |x| → B ≤ |f x|

def OnGaps (f : ℝ → ℝ) (xs : List ℝ) : Prop :=
  ∀ a b : ℝ, a < b → (∀ z∈xs, z∉Ioo a b) →
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)

def portion (f : ℝ → ℝ) (a b y : ℝ) : Set ℝ := {x | f x=y ∧ a<x ∧ x<b}

theorem branch {f : ℝ → ℝ} {a b : ℝ} (ord : a<b) (cont : ContinuousOn f (Icc a b))
    (mon : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) (y : ℝ) :
    ∃ X : Finset ℝ, (∀ x, x∈X ↔ x∈portion f a b y) ∧ X.card=crossing y (f a) (f b) := by
  classical
  have ha : a∈Icc a b := ⟨le_rfl,ord.le⟩
  have hb : b∈Icc a b := ⟨ord.le,le_rfl⟩
  have inj := mon.elim StrictMonoOn.injOn StrictAntiOn.injOn
  by_cases hit : (f a<y ∧ y<f b) ∨ (f b<y ∧ y<f a)
  · obtain ⟨w,hw,eq⟩ : y∈f '' Ioo a b :=
      hit.elim (fun h => intermediate_value_Ioo ord.le cont h) (fun h => intermediate_value_Ioo' ord.le cont h)
    refine ⟨{w},?_,by simp [crossing,hit]⟩
    intro x
    rw [Finset.mem_singleton]
    exact ⟨fun h => h ▸ ⟨eq,hw⟩,fun h => inj ⟨h.2.1.le,h.2.2.le⟩ ⟨hw.1.le,hw.2.le⟩ (h.1.trans eq.symm)⟩
  · refine ⟨∅,?_,by simp [crossing,hit]⟩
    intro x
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨rfl,ax,xb⟩
    have hx : x∈Icc a b := ⟨ax.le,xb.le⟩
    exact hit (mon.elim (fun h => Or.inl ⟨h ha hx ax,h hx hb xb⟩) (fun h => Or.inr ⟨h hx hb xb,h ha hx ax⟩))

private theorem glue {f : ℝ → ℝ} {a t b y : ℝ} (at' : a<t) (tb : t<b) {L R : Finset ℝ}
    (left : ∀ x,x∈L ↔ x∈portion f a t y) (right : ∀ x,x∈R ↔ x∈portion f t b y) :
    ∃ X : Finset ℝ, (∀ x,x∈X ↔ x∈portion f a b y) ∧ X.card=L.card+(if f t=y then 1 else 0)+R.card := by
  classical
  have apart : Disjoint L R := Finset.disjoint_left.mpr (by
    intro x hx hy
    exact ((left x).mp hx).2.2.asymm ((right x).mp hy).2.1)
  have miss : t∉L∪R := by simp [left,right,portion]
  by_cases event : f t=y
  · refine ⟨insert t (L∪R),?_,?_⟩
    · intro x; simp only [Finset.mem_insert,Finset.mem_union,left,right,portion,Set.mem_setOf_eq]
      rcases lt_trichotomy x t with h | rfl | h <;> grind
    · rw [Finset.card_insert_of_notMem miss,Finset.card_union_of_disjoint apart,if_pos event]; omega
  · refine ⟨L∪R,?_,?_⟩
    · intro x; simp only [Finset.mem_union,left,right,portion,Set.mem_setOf_eq]
      rcases lt_trichotomy x t with h | rfl | h <;> grind
    · simp [Finset.card_union_of_disjoint apart,event]

theorem ordered {f : ℝ → ℝ} (cont : Continuous f) {xs : List ℝ} (ord : xs.Pairwise (·<·))
    {a b : ℝ} (ab : a<b) (inside : ∀ x∈xs,x∈Ioo a b)
    (gaps : ∀ c d : ℝ, a≤c → c<d → d≤b → (∀ x∈xs,x∉Ioo c d) →
      StrictMonoOn f (Icc c d) ∨ StrictAntiOn f (Icc c d)) (y : ℝ) :
    ∃ X : Finset ℝ, (∀ x,x∈X ↔ x∈portion f a b y) ∧ X.card=traceCount y (f a) (xs.map f) (f b) := by
  induction xs generalizing a with
  | nil => exact branch ab cont.continuousOn (gaps a b le_rfl ab le_rfl (by simp)) y
  | cons t ts ih =>
    obtain ⟨at',tb⟩ := inside t List.mem_cons_self
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    have before := gaps a t le_rfl at' tb.le (by
      intro x hx h
      rcases List.mem_cons.mp hx with rfl | later
      · exact lt_irrefl _ h.2
      · exact (first x later).asymm h.2)
    obtain ⟨L,l,lc⟩ := branch at' cont.continuousOn before y
    obtain ⟨R,r,rc⟩ := ih rest tb (fun x hx => ⟨first x hx,(inside x (List.mem_cons_of_mem _ hx)).2⟩) (by
      intro c d tc cd db none
      apply gaps c d (at'.le.trans tc) cd db
      intro x hx mem
      rcases List.mem_cons.mp hx with rfl | tail
      · exact tc.not_gt mem.1
      · exact none x tail mem)
    obtain ⟨X,supp,cost⟩ := glue at' tb l r
    exact ⟨X,supp,by simpa only [List.map_cons,traceCount,lc,rc] using cost⟩

theorem global_profile {f : ℝ → ℝ} (cont : Continuous f) (tails : DivergentTails f) {xs : List ℝ}
    (ord : xs.Pairwise (·<·)) (gaps : OnGaps f xs) (y : ℝ) :
    {x | f x=y}.Finite ∧ ∃ a b, a<b ∧ (∀ x∈xs,x∈Ioo a b) ∧
      {x | f x=y}.ncard=traceCount y (f a) (xs.map f) (f b) := by
  classical
  obtain ⟨A,bound⟩ := tails (|y|+1)
  let cuts := insert (0:ℝ) xs.toFinset
  obtain ⟨lo,hlo⟩ := cuts.finite_toSet.bddBelow
  obtain ⟨hi,hhi⟩ := cuts.finite_toSet.bddAbove
  let a := min lo (-A)-1
  let b := max hi A+1
  have incl (x : ℝ) (hx : x∈cuts) : x∈Ioo a b := by
    have l := hlo hx; have r := hhi hx
    dsimp [a,b]; constructor <;> linarith [min_le_left lo (-A),le_max_left hi A]
  have zero := incl 0 (Finset.mem_insert_self ..)
  have ab := zero.1.trans zero.2
  have inside (x : ℝ) (hx : x∈xs) := incl x (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))
  obtain ⟨X,supp,cost⟩ := ordered cont ord ab inside (fun c d _ cd _ h => gaps c d cd h) y
  have eq : (X : Set ℝ)={x | f x=y} := by
    ext x; change x∈X ↔ f x=y; rw [supp]
    refine ⟨And.left,fun hx => ⟨hx,?_⟩⟩
    have h : |x|<A := by
      by_contra! large
      have bad := bound x large; rw [hx] at bad; linarith
    have p := abs_lt.mp h
    dsimp [a,b]; constructor <;> linarith [min_le_right lo (-A),le_max_right hi A]
  exact ⟨eq ▸ X.finite_toSet,a,b,ab,inside,by rw [← eq,Set.ncard_coe_finset,cost]⟩

end
end HiddenDegree.ContinuousBranches
