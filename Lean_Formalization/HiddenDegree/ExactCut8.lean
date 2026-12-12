import HiddenDegree.CutExactRow
import HiddenDegree.CutRadius8
namespace HiddenDegree.FiniteCutUpper
open CutTableWitnesses
theorem extrema_8 : ExactRow 8 32 4 :=
  exact_of_upper (row := row_8) (by simp [table]) (fun _ => universal cut_radius_8)
end HiddenDegree.FiniteCutUpper
