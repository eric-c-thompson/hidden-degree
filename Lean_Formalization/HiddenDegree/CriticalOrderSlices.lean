import HiddenDegree.CriticalOrderCounts
namespace HiddenDegree.CriticalRankWords

def extensions (d m : Nat) (ps : List Word) : Finset Nat :=
  ((ps.flatMap (extend d m)).map (wordCode d)).toFinset

theorem extensions_append (d m : Nat) (a b : List Word) :
    extensions d m (a++b)=extensions d m a ∪ extensions d m b := by
  simp [extensions,List.flatMap_append,List.map_append]

def tailCodes (d m offset : Nat) := extensions d m ((words d m).drop offset)
def sliceCodes (d m offset size : Nat) :=
  extensions d m (((words d m).drop offset).take size)

theorem tail_split (d m offset size : Nat) :
    tailCodes d m offset=sliceCodes d m offset size ∪ tailCodes d m (offset+size) := by
  unfold tailCodes sliceCodes
  rw [←extensions_append,←List.drop_drop,List.take_append_drop]

theorem spatial_eight : spatialMasks 8=tailCodes 8 6 0 := by
  rfl

end HiddenDegree.CriticalRankWords
