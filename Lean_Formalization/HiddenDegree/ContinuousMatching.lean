import HiddenDegree.ContinuousPolarity
import HiddenDegree.ContinuousAlternation
import HiddenDegree.MatchingContinuousProfiles

namespace HiddenDegree.ContinuousTurns
open Set ContinuousBranches BranchProfile
noncomputable section

private theorem wide {a y t : ℝ} (h : |y|+|t| < |a|) :
    (y<a ↔ t<a) ∧ (a<y ↔ ¬t<a) := by
  rcases le_total 0 a with pos | neg
  · rw [abs_of_nonneg pos] at h
    have Y : y < a := by linarith [le_abs_self y,abs_nonneg t]
    have T : t < a := by linarith [le_abs_self t,abs_nonneg y]
    simp [Y,T,Y.not_gt]
  · rw [abs_of_nonpos neg] at h
    have Y : a < y := by linarith [neg_le_abs y,abs_nonneg t]
    have T : a < t := by linarith [neg_le_abs t,abs_nonneg y]
    simp [Y,T,Y.not_gt,T.not_gt]

/-- For fixed y replace both far endpoints by comparison signs determined by
the kinds of the first and last extrema. The actual abscissae may differ
between the two maps. -/
theorem cut_profile {f : ℝ → ℝ} {n : Nat} {xs : Fin (n+1) → ℝ}
    (cont : Continuous f) (tails : DivergentTails f) (order : StrictMono xs)
    (gaps : OnGaps f (List.ofFn xs)) (turn : ∀ i, IsLocalExtr f (xs i)) (y : ℝ) :
    ∃ a b : ℝ,
      counts f y=traceCount y a ((List.ofFn xs).map f) b ∧
      (y<a ↔ IsLocalMin f (xs 0)) ∧ (a<y ↔ ¬IsLocalMin f (xs 0)) ∧
      (y<b ↔ IsLocalMin f (xs (Fin.last n))) ∧ (b<y ↔ ¬IsLocalMin f (xs (Fin.last n))) := by
  obtain ⟨B,Bpos,profile⟩ := profile_beyond cont tails (List.pairwise_ofFn.mpr order) gaps y
  let F := xs 0
  let L := xs (Fin.last n)
  obtain ⟨A,far⟩ := tails (|y|+|f F|+|f L|+1)
  let a := min (-B) (min (-A) F)-1
  let b := max B (max A L)+1
  have ha : a ≤ -B := by dsimp [a]; linarith [min_le_left (-B) (min (-A) F)]
  have hb : B ≤ b := by dsimp [b]; linarith [le_max_left B (max A L)]
  have al : a<F := by dsimp [a]; linarith [min_le_right (-B) (min (-A) F),min_le_right (-A) F]
  have lr : L<b := by dsimp [b]; linarith [le_max_right B (max A L),le_max_right A L]
  have alarge : A≤|a| := by
    have neg : a ≤ 0 := by linarith
    rw [abs_of_nonpos neg]; dsimp [a]; linarith [min_le_right (-B) (min (-A) F),min_le_left (-A) F]
  have blarge : A≤|b| := by dsimp [b]; linarith [le_abs_self b,le_max_right B (max A L),le_max_left A L]
  have left := gaps a F al (by
    intro z hz h; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact (order.monotone (Fin.zero_le k)).not_gt h.2)
  have right := gaps L b lr (by
    intro z hz h; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact (order.monotone (Fin.le_last k)).not_gt h.1)
  have l := (endpoint_kinds al left).2 (turn 0)
  have r := (endpoint_kinds lr right).1 (turn (Fin.last n))
  have lwide := wide (y := y) (t := f F) (a := f a) (by linarith [far a alarge,abs_nonneg (f L)])
  have rwide := wide (y := y) (t := f L) (a := f b) (by linarith [far b blarge,abs_nonneg (f F)])
  refine ⟨f a,f b,profile a b ha hb,lwide.1.trans l.symm,lwide.2.trans (not_congr l.symm),
    rwide.1.trans r.symm,rwide.2.trans (not_congr r.symm)⟩

theorem matching {f g : ℝ → ℝ} {n : Nat} {xs zs : Fin (n+1) → ℝ}
    (cf : Continuous f) (cg : Continuous g) (tf : DivergentTails f) (tg : DivergentTails g)
    (ox : StrictMono xs) (oz : StrictMono zs) (gf : OnGaps f (List.ofFn xs)) (gg : OnGaps g (List.ofFn zs))
    (xf : ∀ i, IsLocalExtr f (xs i)) (zg : ∀ i, IsLocalExtr g (zs i))
    (values : ∀ i, f (xs i)=g (zs i))
    (left : IsLocalMin f (xs 0) ↔ IsLocalMin g (zs 0))
    (right : IsLocalMin f (xs (Fin.last n)) ↔ IsLocalMin g (zs (Fin.last n))) :
    counts f=counts g := by
  funext y
  obtain ⟨a,b,P,ya,ay,yb,by'⟩ := cut_profile cf tf ox gf xf y
  obtain ⟨c,d,Q,yc,cy,yd,dy⟩ := cut_profile cg tg oz gg zg y
  have eq : (List.ofFn xs).map f=(List.ofFn zs).map g := by
    rw [List.map_ofFn,List.map_ofFn]; exact congrArg List.ofFn (funext values)
  rw [P,Q,eq]
  exact trace_endpoints _ (ay.trans ((not_congr left).trans cy.symm))
    (ya.trans (left.trans yc.symm)) (by'.trans ((not_congr right).trans dy.symm)) (yb.trans (right.trans yd.symm))

end
end HiddenDegree.ContinuousTurns
