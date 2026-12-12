import HiddenDegree.CutExactRow
import HiddenDegree.ParallelCut10
namespace HiddenDegree.FiniteCutUpper
open CutTableWitnesses
theorem extrema_10 : ExactRow 10 50 5 :=
  exact_of_upper (row := row_10) (by simp [table]) (fun _ => CutParallelCoverage.universal_10)
end HiddenDegree.FiniteCutUpper
