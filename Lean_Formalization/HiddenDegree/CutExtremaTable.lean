import HiddenDegree.CutGreatest
import HiddenDegree.ExactCut8
import HiddenDegree.ChoiceCut9
import HiddenDegree.ExactCut10
import HiddenDegree.ChoiceCut11
import HiddenDegree.ChoiceCut12
import HiddenDegree.ChoiceCut13
import HiddenDegree.ChoiceCut14
import HiddenDegree.ChoiceCut15
import HiddenDegree.ChoiceCut16
import HiddenDegree.ChoiceCut17
import HiddenDegree.ChoiceCut18
import HiddenDegree.ChoiceCut19
import HiddenDegree.ChoiceCut20
import HiddenDegree.ChoiceCut21
import HiddenDegree.ChoiceCut22

namespace HiddenDegree.FiniteCutUpper
open CutTableWitnesses

/-- The two columns from the supplement, interpreted as maxima over all
realizable normalized supports with a given greatest reachable height. -/
def maxima (r t p : Nat) : Prop :=
  IsGreatest (totalValues r) t ∧ IsGreatest (peakValues r) p

private theorem extrema_1 : ExactRow 1 1 1 :=
  exact_of_upper (row := row_1) (by simp [table]) (fun _ => universal radius_one)

private theorem extrema_2 : ExactRow 2 2 1 :=
  exact_of_upper (row := row_2) (by simp [table]) (fun _ => universal radius_two)

private theorem extrema_3 : ExactRow 3 4 2 :=
  exact_of_upper (row := row_3) (by simp [table]) (fun _ => universal radius_three)

private theorem extrema_4 : ExactRow 4 8 2 :=
  exact_of_upper (row := row_4) (by simp [table]) (fun _ => universal radius_four)

private theorem extrema_5 : ExactRow 5 10 3 :=
  exact_of_upper (row := row_5) (by simp [table]) (fun _ => universal radius_five)

private theorem extrema_6 : ExactRow 6 18 3 :=
  exact_of_upper (row := row_6) (by simp [table]) (fun _ => universal radius_six)

private theorem extrema_7 : ExactRow 7 20 4 :=
  exact_of_upper (row := row_7) (by simp [table]) (fun _ => universal radius_seven)

def totalFormula (r : Nat) : Nat :=
  if r=1 then 1 else if r%2=0 then r*r/2 else (r-1)*(r-1)/2+2

theorem sharp_through_twenty_two (r : Nat) (low : 1≤r) (high : r≤22) :
    maxima r (totalFormula r) ((r+1)/2) := by
  interval_cases r
  · exact greatest extrema_1
  · exact greatest extrema_2
  · exact greatest extrema_3
  · exact greatest extrema_4
  · exact greatest extrema_5
  · exact greatest extrema_6
  · exact greatest extrema_7
  · exact greatest extrema_8
  · exact greatest CutChoiceCheck.extrema_9
  · exact greatest extrema_10
  · exact greatest CutChoiceCheck.extrema_11
  · exact greatest CutChoiceCheck.extrema_12
  · exact greatest CutChoiceCheck.extrema_13
  · exact greatest CutChoiceCheck.extrema_14
  · exact greatest CutChoiceCheck.extrema_15
  · exact greatest CutChoiceCheck.extrema_16
  · exact greatest CutChoiceCheck.extrema_17
  · exact greatest CutChoiceCheck.extrema_18
  · exact greatest CutChoiceCheck.extrema_19
  · exact greatest CutChoiceCheck.extrema_20
  · exact greatest CutChoiceCheck.extrema_21
  · exact greatest CutChoiceCheck.extrema_22

theorem published_columns :
    (table.map (fun row => (row.r,row.total,row.peak))) =
      ((List.range 22).map fun i => (i+1,totalFormula (i+1),(i+2)/2)) := by
  decide +kernel

end HiddenDegree.FiniteCutUpper
