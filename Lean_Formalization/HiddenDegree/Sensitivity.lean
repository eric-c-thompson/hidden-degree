import HiddenDegree.RoutingUpper
import HiddenDegree.PolynomialConsequences

/-! Sensitivity of actual odd polynomial minimum degrees to inserted labels. -/
namespace HiddenDegree.Sensitivity
open Walk MidpointGraphs PolynomialBounds PolynomialFibers PolynomialConsequences Routing
open scoped Classical
noncomputable section

abbrev degree (A : List Nat) (h : OddWalkRealizable A) :=
  minimumDegree (actualOddLabels A) (odd_spectrum_realizable h)

private theorem bill_sum (A : List Nat) :
    independentWitnessCost A = ∑ a∈A.toFinset,witnessCost A a := by
  rw [independentWitnessCost,bill,Finset.sum_map_toList]

theorem error_bounds {r : Nat} (A : List Nat) (h : OddWalkRealizable A)
    (cap : ∀ a∈A,a≤2*r) : 1+independentWitnessCost A ≤ degree A h ∧
      degree A h ≤ 1+independentWitnessCost A + 4*r*rothNumberNat (r+1) := by
  rw [degree,odd_minimum_degree h]
  obtain ⟨ks,_,cost,supp⟩ := CollapseComparison.minimum_attained h
  have lo := compulsory_lower_bound supp
  obtain ⟨l,hl,hs,hb⟩ := covering_tour A h
  have m : 1+length 0 l ∈ CollapseComparison.walkCosts A := ⟨l,hl,rfl,hs⟩
  have min := Nat.sInf_le m
  change CollapseComparison.minimum A h ≤ _ at min
  have tree := reachable_tree_bound A ((root_component_criterion A).mp h).1 cap
  have base := tree.trans (Nat.mul_le_mul_right r (Nat.sub_le ..))
  have e : 2*mst (reachableGraph A) ≤ 4*r*rothNumberNat (r+1) := by
    calc _ ≤ 2*((2*rothNumberNat (r+1))*r) := Nat.mul_le_mul_left 2 base
         _ = _ := by ring
  omega

/-- The first inequality of Corollary 6.6, allowing arbitrary pairs of
realizable odd label sets under the same cap. Subset pairs are included. -/
theorem sensitivity {r : Nat} (A B : List Nat) (ha : OddWalkRealizable A) (hb : OddWalkRealizable B)
    (ca : ∀ a∈A,a≤2*r) (cb : ∀ b∈B,b≤2*r) :
    |((degree B hb : ℤ) - degree A ha) -
      ((independentWitnessCost B : ℤ) - independentWitnessCost A)| ≤ (4*r*rothNumberNat (r+1) : Nat) := by
  obtain ⟨loA,hiA⟩ := error_bounds A ha ca
  obtain ⟨loB,hiB⟩ := error_bounds B hb cb
  apply abs_le.mpr
  omega

private theorem cost_mono {A B : List Nat} (inc : ∀ a∈A,a∈B) (hr : OddWalkRealizable A)
    {a : Nat} (ha : a∈A) : witnessCost B a ≤ witnessCost A a := by
  obtain ⟨x,y,hx,hy,rfl,dist⟩ := witnessCost_attained hr ha
  exact (witnessCost_le (hx.mono inc) (hy.mono inc)).trans_eq dist

theorem capped_cost {B : List Nat} {r b : Nat} (hr : OddWalkRealizable B)
    (cap : ∀ a∈B,a≤2*r) (hb : b∈B) : witnessCost B b ≤ r := by
  obtain ⟨x,y,hx,hy,_,dist⟩ := witnessCost_attained hr hb
  have := cap _ hx.formal
  have := cap _ hy.formal
  unfold distance at dist
  omega

private theorem charge {A B : List Nat} (ha : OddWalkRealizable A) (hb : OddWalkRealizable B)
    (inc : ∀ a∈A,a∈B) {r : Nat} (cap : ∀ a∈B,a≤2*r)
    (D : Finset Nat) (old : D ⊆ A.toFinset) (zero : ∀ a∈D,witnessCost B a=0) :
    independentWitnessCost B + (∑ a∈D,witnessCost A a) ≤
      independentWitnessCost A + r*(B.toFinset \ A.toFinset).card := by
  classical
  have ab : A.toFinset ⊆ B.toFinset := fun _ h => List.mem_toFinset.mpr (inc _ (List.mem_toFinset.mp h))
  have s1 := Finset.sum_sdiff old (f := witnessCost A)
  have s2 := Finset.sum_sdiff old (f := witnessCost B)
  have s3 := Finset.sum_sdiff ab (f := witnessCost B)
  have free := Finset.sum_eq_zero zero
  have mono : (∑ a∈A.toFinset \ D,witnessCost B a) ≤ ∑ a∈A.toFinset \ D,witnessCost A a :=
    Finset.sum_le_sum (fun _ h => cost_mono inc ha (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1))
  have fresh : (∑ a∈B.toFinset \ A.toFinset,witnessCost B a) ≤ (B.toFinset \ A.toFinset).card*r := by
    calc _ ≤ ∑ _a∈B.toFinset \ A.toFinset,r := Finset.sum_le_sum (fun _ h =>
              capped_cost hb cap (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1))
         _ = _ := by simp
  rw [bill_sum,bill_sum,Nat.mul_comm r]
  omega

/-- Degree increase per newly inserted normalized count (Theorem 6.7). -/
theorem growth {A B : List Nat} {r : Nat} (ha : OddWalkRealizable A) (hb : OddWalkRealizable B)
    (inc : ∀ a∈A,a∈B) (cap : ∀ a∈B,a≤2*r) :
    (degree B hb : ℤ) - degree A ha ≤
      (r*(B.toFinset \ A.toFinset).card + 4*r*rothNumberNat (r+1) : Nat) := by
  have change := charge ha hb inc cap ∅ (by simp) (by simp)
  simp only [Finset.sum_empty,Nat.add_zero] at change
  have lo := (error_bounds A ha (fun a h => cap a (inc a h))).1
  have up := (error_bounds B hb cap).2
  omega

private theorem reverse_reaches {A : List Nat} {x y : Nat} (path : Reaches A x y) : Reaches A y x := by
  induction path with
  | refl h => exact .refl h
  | step p hy ne e ih =>
    exact (Reaches.step (.refl hy) p.formal ne.symm (by simpa [Nat.add_comm] using e)).trans ih

def component (A : List Nat) (c : Nat) : Finset Nat :=
  (formalVertices A).toFinset.filter (Reaches A c)

theorem component_iff {A : List Nat} {c x : Nat} : x∈component A c ↔ Reaches A c x := by
  simp only [component,Finset.mem_filter,List.mem_toFinset,mem_formalVertices]
  exact ⟨And.right,fun h => ⟨h.formal,h⟩⟩

theorem component_inaccessible {A : List Nat} {c x : Nat} (out : ¬Reaches A 0 c)
    (hx : x∈component A c) : ¬Reaches A 0 x :=
  fun h => out (h.trans (reverse_reaches (component_iff.mp hx)))

/-- Insertion joins the entire old component and charges each formerly
inaccessible doubled label once. Differences and the lower bound are signed. -/
theorem component_drop {A : List Nat} {v c r : Nat} (ha : OddWalkRealizable A)
    (hv : Reaches A 0 v) (hc : 2*c∈A) (out : ¬Reaches A 0 c)
    (cap : ∀ a∈A,a≤2*r) (entry : v+c≤2*r) :
    ∃ hb : OddWalkRealizable ((v+c)::A),
      ((∑ z∈component A c,witnessCost A (2*z) : Nat) : ℤ) - r - (4*r*rothNumberNat (r+1) : Nat)
        ≤ (degree A ha : ℤ) - degree ((v+c)::A) hb := by
  classical
  let B := (v+c)::A
  have ne : v≠c := fun e => out (e ▸ hv)
  let hb := insertion_realizable ha hv hc ne
  refine ⟨hb,?_⟩
  have inc (a) (h : a∈A) : a∈B := List.mem_cons_of_mem _ h
  have cb (a) (h : a∈B) : a≤2*r := (List.mem_cons.mp h).elim (fun e => e ▸ entry) (cap a)
  let D := (component A c).image (2*·)
  have saved := charge ha hb inc cb D (by
    intro a h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr (component_iff.mp hx).formal) (by
    intro a h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact witnessCost_double (opens_component hv (component_iff.mp hx) hc ne))
  have new : v+c ∉ A := fun h => out (.step hv hc ne h)
  have diff : B.toFinset \ A.toFinset = {v+c} := by ext n; simp [B]; grind
  rw [diff,Finset.card_singleton,Nat.mul_one] at saved
  have sum : (∑ a∈D,witnessCost A a) = ∑ z∈component A c,witnessCost A (2*z) := by
    apply Finset.sum_image
    intro a _ b _ h
    change 2*a=2*b at h
    omega
  rw [sum] at saved
  change independentWitnessCost B + (∑ z∈component A c,witnessCost A (2*z)) ≤
    independentWitnessCost A + r at saved
  have low := (error_bounds A ha cap).1
  have high := (error_bounds B hb cb).2
  change _ ≤ (degree A ha : ℤ) - degree B hb
  omega

private theorem count_mem {S : Finset Nat} (z : 0∉S) (a : Nat) :
    a∈normalizedOddLabels S ↔ 1+a∈S := by
  simp only [normalizedOddLabels,List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨n,hn,rfl⟩
    have : n≠0 := fun e => z (e ▸ hn)
    simpa only [show 1+(n-1)=n by omega] using hn
  · intro ha
    exact ⟨_,ha,by omega⟩

private theorem norm_real {S : Finset Nat} (hs : Realizable S) (z : 0∉S) :
    OddWalkRealizable (normalizedOddLabels S) := by
  obtain ⟨p,eq⟩ := hs
  obtain ⟨ks,adm,supp,_⟩ := odd_polynomial_walk p _ (eq.trans (actual_normalized_odd z).symm)
  exact ⟨ks,adm,supp⟩

private theorem degree_eq_of_spectrum {A : List Nat} {S : Finset Nat} (eq : actualOddLabels A=S)
    (ha : OddWalkRealizable A) (hs : Realizable S) : degree A ha = minimumDegree S hs := by
  subst S
  rfl

theorem added_counts {S S' : Finset Nat} {r : Nat} (hs : Realizable S) (hs' : Realizable S')
    (inc : S⊆S') (z : 0∉S') (cap : ∀ n∈S',n≤2*r+1) :
    |((minimumDegree S' hs' : ℤ) - minimumDegree S hs) -
      ((independentWitnessCost (normalizedOddLabels S') : ℤ) - independentWitnessCost (normalizedOddLabels S))|
       ≤ (4*r*rothNumberNat (r+1) : Nat) ∧
    (minimumDegree S' hs' : ℤ) - minimumDegree S hs ≤
      (r*(S' \ S).card + 4*r*rothNumberNat (r+1) : Nat) := by
  have zS : 0∉S := fun h => z (inc h)
  let A := normalizedOddLabels S
  let B := normalizedOddLabels S'
  have ha := norm_real hs zS
  have hb := norm_real hs' z
  have sub (a) (h : a∈A) : a∈B := (count_mem z _).mpr (inc ((count_mem zS _).mp h))
  have cb (a) (h : a∈B) : a≤2*r := by have := cap _ ((count_mem z _).mp h); omega
  have first := sensitivity A B ha hb (fun a h => cb a (sub a h)) cb
  have next := growth ha hb sub cb
  have diff : (B.toFinset \ A.toFinset).image (1+·) = S' \ S := by
    ext n
    simp only [Finset.mem_image, Finset.mem_sdiff, List.mem_toFinset,count_mem z,count_mem zS,A,B]
    constructor
    · rintro ⟨k,⟨hm,hn⟩,rfl⟩
      exact ⟨hm,hn⟩
    · rintro ⟨hm,hn⟩
      have nz : n≠0 := fun e => z (e ▸ hm)
      have eq : 1+(n-1)=n := by omega
      exact ⟨n-1,⟨by rwa [eq],by rwa [eq]⟩,eq⟩
  have card := congrArg Finset.card diff
  rw [Finset.card_image_of_injective _ (show Function.Injective (1+· : Nat → Nat) by
    intro a b h; change 1+a=1+b at h; omega)] at card
  rw [degree_eq_of_spectrum (actual_normalized_odd z) hb hs',
      degree_eq_of_spectrum (actual_normalized_odd zS) ha hs] at first next
  exact ⟨first,card ▸ next⟩

end
end HiddenDegree.Sensitivity
