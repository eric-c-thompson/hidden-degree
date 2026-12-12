import HiddenDegree.Cut8Group0
import HiddenDegree.Cut8Group4

namespace HiddenDegree.FiniteCutUpper

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def upperSets_8 : List (Finset Nat) := [(∅ : Finset Nat),({5} : Finset Nat),({6} : Finset Nat),({5,6} : Finset Nat),({7} : Finset Nat),({5,7} : Finset Nat),({6,7} : Finset Nat),({5,6,7} : Finset Nat)]

private theorem upperSets_8_cover : (top 8 4).powerset=upperSets_8.toFinset := by decide +kernel

theorem cut_radius_8 : check 8 32 4=true := by
  apply blocks (n := 4)
  intro H member
  rw [upperSets_8_cover,List.mem_toFinset] at member
  simp only [upperSets_8,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cut_8_0
  · exact cut_8_1
  · exact cut_8_2
  · exact cut_8_3
  · exact cut_8_4
  · exact cut_8_5
  · exact cut_8_6
  · exact cut_8_7

end HiddenDegree.FiniteCutUpper
