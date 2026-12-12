import HiddenDegree.WalkRealization

namespace HiddenDegree.NineCriticalValues
open PolynomialFibers WalkRealization BranchProfile CriticalMatching
noncomputable section

def levels : List Nat := [1,0,3,2,3,2,3,2]

def counts (y : ℝ) : Nat :=
  if y=0 ∨ y=1 then 2 else if y=2 ∨ y=3 then 4 else
  if 0<y ∧ y<1 then 3 else if 2<y ∧ y<3 then 7 else 1

set_option maxHeartbeats 2000000 in
private theorem evaluate (a b y : ℝ) (left : a<y) (right : y<b) :
    traceCount y a (levels.map (fun n => (n:ℝ))) b=counts y := by
  norm_num [levels]
  simp only [traceCount,crossing,left,right,not_lt_of_ge left.le,not_lt_of_ge right.le,
    true_and,and_true,false_and,and_false,or_false,false_or,counts]
  rcases lt_trichotomy y 0 with h0|h0|h0
  · have t0 : y<0 := by linarith
    have t1 : y<1 := by linarith
    have t2 : y<2 := by linarith
    have t3 : y<3 := by linarith
    norm_num [t0, not_lt_of_ge t0.le, t0.ne, t0.ne', t1, not_lt_of_ge t1.le, t1.ne, t1.ne', t2, not_lt_of_ge t2.le, t2.ne, t2.ne', t3, not_lt_of_ge t3.le, t3.ne, t3.ne']
  · subst y; norm_num
  rcases lt_trichotomy y 1 with h1|h1|h1
  · have t0 : 0<y := by linarith
    have t1 : y<1 := by linarith
    have t2 : y<2 := by linarith
    have t3 : y<3 := by linarith
    norm_num [t0, not_lt_of_ge t0.le, t0.ne, t0.ne', t1, not_lt_of_ge t1.le, t1.ne, t1.ne', t2, not_lt_of_ge t2.le, t2.ne, t2.ne', t3, not_lt_of_ge t3.le, t3.ne, t3.ne']
  · subst y; norm_num
  rcases lt_trichotomy y 2 with h2|h2|h2
  · have t0 : 0<y := by linarith
    have t1 : 1<y := by linarith
    have t2 : y<2 := by linarith
    have t3 : y<3 := by linarith
    norm_num [t0, not_lt_of_ge t0.le, t0.ne, t0.ne', t1, not_lt_of_ge t1.le, t1.ne, t1.ne', t2, not_lt_of_ge t2.le, t2.ne, t2.ne', t3, not_lt_of_ge t3.le, t3.ne, t3.ne']
  · subst y; norm_num
  rcases lt_trichotomy y 3 with h3|h3|h3
  · have t0 : 0<y := by linarith
    have t1 : 1<y := by linarith
    have t2 : 2<y := by linarith
    have t3 : y<3 := by linarith
    norm_num [t0, not_lt_of_ge t0.le, t0.ne, t0.ne', t1, not_lt_of_ge t1.le, t1.ne, t1.ne', t2, not_lt_of_ge t2.le, t2.ne, t2.ne', t3, not_lt_of_ge t3.le, t3.ne, t3.ne']
  · subst y; norm_num
  · have t0 : 0<y := by linarith
    have t1 : 1<y := by linarith
    have t2 : 2<y := by linarith
    have t3 : 3<y := by linarith
    norm_num [t0, not_lt_of_ge t0.le, t0.ne, t0.ne', t1, not_lt_of_ge t1.le, t1.ne, t1.ne', t2, not_lt_of_ge t2.le, t2.ne, t2.ne', t3, not_lt_of_ge t3.le, t3.ne, t3.ne']

theorem degree_nine :
    ∃ (p : RealPolynomial) (xs : List ℝ), p.val.natDegree=9 ∧ xs.Pairwise (·<·) ∧
      (∀ x,p.val.derivative.eval x=0 ↔ x∈xs) ∧
      xs.map p.val.eval=[1,0,3,2,3,2,3,2] ∧
      (∀ y,fiberCount p y=counts y) ∧ spectrum p={1,2,3,4,7} := by
  classical
  have alt : Alternates true levels := by norm_num [levels,Alternates]
  obtain ⟨p,xs,deg,order,crit,images,pos⟩ := realize_alternating_list levels true alt (by
    intro i hi len
    have eq : i=6 := by simp [levels] at len; omega
    subst i; norm_num [levels])
  change p.val.natDegree=9 at deg
  have eval (y : ℝ) : fiberCount p y=counts y := by
    obtain ⟨u,v,uv,inside,enc,l,r⟩ := enclose_oriented_fiber p pos.le xs y {y}
    have count := ordered_branch_count p y xs order uv inside (fun t _ _ h => (crit t).mp h)
    rw [enc,images] at count
    have left : p.val.eval u<y := by simpa [deg,Nat.even_iff] using l y (by simp)
    exact count.trans (evaluate _ _ _ left (r y (by simp)))
  refine ⟨p,xs,deg,order,crit,by simpa [levels] using images,eval,?_⟩
  ext n
  rw [mem_spectrum]
  simp only [eval,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨y,rfl⟩
    unfold counts; split_ifs <;> simp
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨-1,by norm_num [counts]⟩
    · exact ⟨0,by norm_num [counts]⟩
    · exact ⟨1/2,by norm_num [counts]⟩
    · exact ⟨2,by norm_num [counts]⟩
    · exact ⟨5/2,by norm_num [counts]⟩

end
end HiddenDegree.NineCriticalValues
