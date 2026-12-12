import HiddenDegree.EntryExample

namespace HiddenDegree.EntryTranslation
open Walk EvenShadow LadderEntry FigureTwo CollapseFamily

/-- In the primitive family the graph after translation has all the labels
of the insertion at five. Its actual entry count is six. -/
theorem at_five {q : Nat} (hq : 0 < q) :
    let A := original q
    let B := translated (augmentedSpectrum A 5)
    (∀ a, a∈B ↔ a∈enlarged q) ∧ ¬Reaches A 0 4 ∧ Reaches B 0 4 ∧ 0+4∉A ∧ 0+4∈B := by
  have eq (a) : a∈translated (augmentedSpectrum (original q) 5) ↔ a∈enlarged q := by
    rw [translated_augmented _ (by decide : 0 < 5)]
    simp [enlarged,or_comm]
  have after := hidden_reachable_after (q := q) (i := 0) (by omega)
  have before : 4∉core q := by rw [mem_core]; omega
  exact ⟨eq,fun reach => before ((original_component hq _).mp reach),
    after.mono (fun a h => (eq a).mpr h),
    fun h => by have := (mem_original _ _).mp h; omega,(eq 4).mpr (by simp [enlarged])⟩

end HiddenDegree.EntryTranslation
