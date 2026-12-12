import HiddenDegree.PolynomialConsequences

/-! The supplementary covering tree at q=8, traversed in both directions. -/
namespace HiddenDegree.FigureTwo
open Walk PolynomialFibers PolynomialConsequences PolynomialBounds

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def doubledTreeTour : List Nat := [5,0,4,12,28,44,60,76,92,108,124,108,92,76,60,44,28,12,4,20,36,52,68,84,100,116,100,84,68,52,36,20,4,0,8,40,72,104,72,40,8,0,24,56,88,120,128,120,88,56,24,0]

private def steps (x : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | y::rest => (x,y)::steps y rest

theorem doubled_tree_edges :
    (steps 0 doubledTreeTour).Perm (tree ++ tree.map Prod.swap) := by decide

theorem doubled_tree_support :
    OddAdmissible doubledTreeTour ∧ 1+length 0 doubledTreeTour=947 ∧
    ∀ n,n∈emissions 0 0 doubledTreeTour ↔ n∈enlarged 8 := by
  exact ⟨rfl,by decide,sameSupport_iff.mp (by decide)⟩

theorem doubled_tree_polynomial :
    ∃ p : RealPolynomial,p.val.natDegree=947 ∧ spectrum p=insert 5 (originalSpectrum 8) := by
  obtain ⟨adm,budget,support⟩ := doubled_tree_support
  obtain ⟨p,de,spec⟩ := WalkRealization.walk_to_polynomial false doubledTreeTour adm
  refine ⟨p,de.trans budget,?_⟩
  rw [spec,← enlarged_is_insert]
  ext n
  change n∈(emissions 1 0 doubledTreeTour).toFinset ↔ _
  rw [emissions_shift 1 0 doubledTreeTour]
  simp only [actualOddLabels,List.mem_toFinset,List.mem_map,support]

end HiddenDegree.FigureTwo
