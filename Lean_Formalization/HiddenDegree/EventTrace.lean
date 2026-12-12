import HiddenDegree.EventSides

namespace HiddenDegree.EventSides
open PolynomialFibers ContinuousBranches ContinuousTurns CriticalLevels BranchProfile Set
noncomputable section

/-- Count the open branches that pass strictly through the central ordinate. -/
def interior (f : ℝ → ℝ) (c x : ℝ) : List ℝ → ℝ → Nat
  | [],y => crossing c (f x) (f y)
  | t::ts,y => crossing c (f x) (f t)+interior f c t ts y

theorem trace_three_for (f : ℝ → ℝ) (sep : ∀ x, ¬(IsLocalMin f x ∧ IsLocalMax f x)) {l c r : ℝ} (lc : l<c) (cr : c<r)
    (xs : List ℝ) {x y : ℝ} (xy : x<y) (ord : xs.Pairwise (·<·))
    (inside : ∀ t∈xs,t∈Ioo x y) (turn : ∀ t∈xs,IsLocalExtr f t)
    (isol : ∀ t∈xs,OutsideOrCenter l c r (f t))
    (xx : OutsideOrCenter l c r (f x)) (yy : OutsideOrCenter l c r (f y))
    (tx : f x=c → IsLocalExtr f x) (ty : f y=c → IsLocalExtr f y)
    (gaps : ∀ u v,x≤u → u<v → v≤y → (∀ z∈xs,z∉Ioo u v) →
      StrictMonoOn f (Icc u v) ∨ StrictAntiOn f (Icc u v)) :
    let s := interior f c x xs y
    let a := (xs.map (minHit f c)).sum
    let b := (xs.map (maxHit f c)).sum
    traceCount l (f x) (xs.map f) (f y)=s+2*b+maxHit f c x+maxHit f c y ∧
    traceCount c (f x) (xs.map f) (f y)=s+a+b ∧
    traceCount r (f x) (xs.map f) (f y)=s+2*a+minHit f c x+minHit f c y := by
  classical
  induction xs generalizing x with
  | nil =>
    obtain ⟨L,R⟩ := local_branch_for f sep lc cr xy (gaps x y le_rfl xy le_rfl (by simp)) xx yy tx ty
    simpa [interior,traceCount] using And.intro L R
  | cons t ts ih =>
    obtain ⟨xt,ty'⟩ := inside t List.mem_cons_self
    obtain ⟨first,order⟩ := List.pairwise_cons.mp ord
    have ext := turn t List.mem_cons_self
    have ti := isol t List.mem_cons_self
    have isolated : f t≠l ∧ f t≠r := by rcases ti with h|h|h <;> constructor <;> linarith
    have mon := gaps x t le_rfl xt ty'.le (by
      intro z hz mem
      rcases List.mem_cons.mp hz with rfl|rest
      · exact lt_irrefl _ mem.2
      · exact (first z rest).asymm mem.2)
    obtain ⟨left,right⟩ := local_branch_for f sep lc cr xt mon xx ti tx (fun _ => ext)
    obtain ⟨L,C,R⟩ := ih ty' order (fun z hz => ⟨first z hz,(inside z (List.mem_cons_of_mem _ hz)).2⟩)
      (fun z hz => turn z (List.mem_cons_of_mem _ hz)) (fun z hz => isol z (List.mem_cons_of_mem _ hz))
      ti (fun _ => ext) (by
        intro u v tu uv vy no
        apply gaps u v (xt.le.trans tu) uv vy
        intro z hz mem
        rcases List.mem_cons.mp hz with rfl|rest
        · exact tu.not_gt mem.1
        · exact no z rest mem)
    have center : (if f t=c then 1 else 0)=minHit f c t+maxHit f c t := by
      have unique := sep t
      by_cases hit : f t=c
      · rcases ext with low|high
        · have no : ¬IsLocalMax f t := fun h => unique ⟨low,h⟩
          simpa [minHit,maxHit,hit,no] using (show IsLocalMin f t from low)
        · have no : ¬IsLocalMin f t := fun h => unique ⟨h,high⟩
          simpa [minHit,maxHit,hit,no] using (show IsLocalMax f t from high)
      · simp [minHit,maxHit,hit]
    simp only [List.map_cons,List.sum_cons,traceCount,interior,if_neg isolated.1,if_neg isolated.2,
      center,Nat.add_zero]
    omega

theorem trace_three (p : RealPolynomial) {l c r : ℝ} (lc : l<c) (cr : c<r)
    (xs : List ℝ) {x y : ℝ} (xy : x<y) (ord : xs.Pairwise (·<·))
    (inside : ∀ t∈xs,t∈Ioo x y) (turn : ∀ t∈xs,IsLocalExtr p.val.eval t)
    (isol : ∀ t∈xs,OutsideOrCenter l c r (p.val.eval t))
    (xx : OutsideOrCenter l c r (p.val.eval x)) (yy : OutsideOrCenter l c r (p.val.eval y))
    (tx : p.val.eval x=c → IsLocalExtr p.val.eval x) (ty : p.val.eval y=c → IsLocalExtr p.val.eval y)
    (gaps : ∀ u v,x≤u → u<v → v≤y → (∀ z∈xs,z∉Ioo u v) →
      StrictMonoOn p.val.eval (Icc u v) ∨ StrictAntiOn p.val.eval (Icc u v)) :
    let f := p.val.eval
    let s := interior f c x xs y
    let a := (xs.map (minimumAt p c)).sum
    let b := (xs.map (maximumAt p c)).sum
    traceCount l (f x) (xs.map f) (f y)=s+2*b+maximumAt p c x+maximumAt p c y ∧
    traceCount c (f x) (xs.map f) (f y)=s+a+b ∧
    traceCount r (f x) (xs.map f) (f y)=s+2*a+minimumAt p c x+minimumAt p c y :=
  trace_three_for p.val.eval (exclusive p) lc cr xs xy ord inside turn isol xx yy tx ty gaps

end
end HiddenDegree.EventSides
