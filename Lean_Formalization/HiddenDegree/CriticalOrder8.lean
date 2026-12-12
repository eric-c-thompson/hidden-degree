import HiddenDegree.CriticalEightBatch0
import HiddenDegree.CriticalEightBatch36
import HiddenDegree.CriticalEightBatch72
import HiddenDegree.CriticalEightBatch108
import HiddenDegree.CriticalEightBatch144
import HiddenDegree.CriticalEightBatch180
import HiddenDegree.CriticalEightBatch216
import HiddenDegree.CriticalEightBatch252
import HiddenDegree.CriticalOrder7
namespace HiddenDegree.CriticalRankWords
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

def masks_8 : Finset Nat := ([2, 7, 14, 29, 31, 42, 46, 58, 62, 87, 93, 95, 117, 119, 125, 127, 146, 174, 190, 234, 238, 250, 254, 295, 309, 349, 351, 373, 383, 469, 471, 477, 479, 493, 501, 503, 509, 511] : List Nat).toFinset
private theorem spatial_8 : spatialMasks 8=([29, 31, 87, 93, 95, 117, 119, 125, 127, 295, 309, 349, 351, 373, 383, 469, 471, 477, 479, 493, 501, 503, 509, 511] : List Nat).toFinset := by
  rw [spatial_eight]
  rw [tail_split 8 6 0 36,eight_batch_0]
  simp only [show 0+36=36 by decide]
  rw [tail_split 8 6 36 36,eight_batch_36]
  simp only [show 36+36=72 by decide]
  rw [tail_split 8 6 72 36,eight_batch_72]
  simp only [show 72+36=108 by decide]
  rw [tail_split 8 6 108 36,eight_batch_108]
  simp only [show 108+36=144 by decide]
  rw [tail_split 8 6 144 36,eight_batch_144]
  simp only [show 144+36=180 by decide]
  rw [tail_split 8 6 180 36,eight_batch_180]
  simp only [show 180+36=216 by decide]
  rw [tail_split 8 6 216 36,eight_batch_216]
  simp only [show 216+36=252 by decide]
  rw [tail_split 8 6 252 29,eight_batch_252]
  simp only [show 252+29=281 by decide]
  rw [show tailCodes 8 6 281=∅ by decide +kernel]
  decide +kernel
theorem direct_8 : through 8=masks_8 := by
  rw [through_succ 7,direct_7,spatial_8]
  decide +kernel
open Enumeration

/-- A prefix exceeding the degree bound cannot contribute to a terminal
state. Filtering before descent saves memory on the longest paths. -/
private def affordable (ε M D : Nat) (s : State) : Nat → List State
  | 0 => if 1+s.cost≤D then [s] else []
  | t+1 => if 1+s.cost≤D then
      ((List.range (M/2+1)).filter (fun j => decide (Enabled ε M s.height j))).flatMap
        (fun j => affordable ε M D (next ε s j) t)
    else []

private theorem affordable_iff (ε M D : Nat) (s out : State) (t : Nat) :
    out∈affordable ε M D s t ↔ out∈states ε M s t ∧ 1+out.cost≤D := by
  induction t generalizing s with
  | zero =>
    by_cases ok : 1+s.cost≤D <;> simp [affordable,states,ok] <;> grind
  | succ t ih =>
    by_cases ok : 1+s.cost≤D
    · simp only [affordable,if_pos ok,states,List.mem_flatMap,ih]
      exact ⟨fun ⟨j,hj,mem,bd⟩ => ⟨⟨j,hj,mem⟩,bd⟩,
        fun ⟨⟨j,hj,mem⟩,bd⟩ => ⟨j,hj,mem,bd⟩⟩
    · rw [affordable,if_neg ok]
      refine ⟨fun h => False.elim (List.not_mem_nil h),?_⟩
      rintro ⟨mem,bd⟩
      obtain ⟨xs,_,_,eq⟩ := (states_iff ..).mp mem
      rw [←eq,follow_cost] at bd
      omega

private def fastTable (M D ε : Nat) :=
  (((List.range D).flatMap (fun t => affordable ε M D (initial ε) t)).filterMap fun s =>
    if s.height=1-ε then some s.mask else none).toFinset

private theorem fastTable_eq (M D ε : Nat) : fastTable M D ε=CriticalOrderGraph.table M D ε := by
  ext B
  simp only [fastTable,List.mem_toFinset,List.mem_filterMap,List.mem_flatMap,
    List.mem_range,affordable_iff,CriticalOrderGraph.mem_table]
  constructor
  · rintro ⟨s,⟨t,ht,mem,bd⟩,eq⟩
    split at eq
    · exact ⟨t,ht,s,mem,by assumption,bd,Option.some.inj eq⟩
    · contradiction
  · rintro ⟨t,ht,s,mem,h,bd,rfl⟩
    exact ⟨s,⟨t,ht,mem,bd⟩,if_pos h⟩

theorem graph_8 : CriticalOrderGraph.allMasks 8 8=masks_8 := by
  rw [CriticalOrderGraph.allMasks,←fastTable_eq,←fastTable_eq]
  decide +kernel
end HiddenDegree.CriticalRankWords
