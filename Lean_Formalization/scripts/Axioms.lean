import HiddenDegree
import Lean.Elab.Print

open Lean Elab Command in
elab "#private_axioms " id:ident : command => do
  let env ← getEnv
  let mut hits := 0
  for m in env.header.modules, data in env.header.moduleData do
    if Name.isPrefixOf `HiddenDegree m.module then
      for ci in data.constants do
        if privateToUserName? ci.name == some id.getId then
          hits := hits + 1
          elabCommand (← `(#print axioms $(mkCIdent ci.name)))
  unless hits == 1 do throwError "expected exactly one private theorem {id}"

-- HiddenDegree/ArcCover.lean
#print axioms HiddenDegree.ArcCover.antidiagonal
#print axioms HiddenDegree.ArcCover.directions
#print axioms HiddenDegree.ArcCover.reverse_arc
#print axioms HiddenDegree.ArcCover.free_loop
#print axioms HiddenDegree.ArcCover.encode_cost
#print axioms HiddenDegree.ArcCover.encode_labels
#print axioms HiddenDegree.ArcCover.encode_route
#print axioms HiddenDegree.ArcCover.decode_route
#print axioms HiddenDegree.ArcCover.cost_sets_equal
#print axioms HiddenDegree.ArcCover.postman_minimum

-- HiddenDegree/BitFamilies.lean
#print axioms HiddenDegree.BitFamilies.stripe_bit
#print axioms HiddenDegree.BitFamilies.mark_label
#print axioms HiddenDegree.BitFamilies.insert_bit

-- HiddenDegree/BranchProfile.lean
#print axioms HiddenDegree.BranchProfile.ordered_branch_count
#private_axioms HiddenDegree.BranchProfile.pair_balance
#print axioms HiddenDegree.BranchProfile.trace_high_low
#print axioms HiddenDegree.BranchProfile.trace_initial_minimum
#print axioms HiddenDegree.WalkRealization.enclose_oriented_fiber

-- HiddenDegree/CachedTransitions.lean
#print axioms HiddenDegree.Enumeration.Projected.Cached.stripeFast_eq
#print axioms HiddenDegree.Enumeration.Projected.Cached.useMask_eq
#private_axioms HiddenDegree.Enumeration.Projected.Cached.insert_zero
#print axioms HiddenDegree.Enumeration.Projected.Cached.add_eq
#print axioms HiddenDegree.Enumeration.Projected.Cached.insert_union
#print axioms HiddenDegree.Enumeration.Projected.Cached.insert_merge
#print axioms HiddenDegree.Enumeration.Projected.Cached.next_eq
#print axioms HiddenDegree.Enumeration.Projected.Cached.certify_row
#print axioms HiddenDegree.Enumeration.Projected.Cached.certify_piece
#print axioms HiddenDegree.Enumeration.Projected.Cached.certify_closed

-- HiddenDegree/Cap21Rows0.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_0
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_1
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_2
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_5

-- HiddenDegree/Cap21Rows12.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_12
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_13
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_14
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_15
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_16
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_17

-- HiddenDegree/Cap21Rows18.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_18
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_19
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_20
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_21
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_22
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_23

-- HiddenDegree/Cap21Rows24.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_24
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_25
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_26
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_27
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_28
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_29

-- HiddenDegree/Cap21Rows30.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_30
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_31
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_32
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_33
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_34
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_35

-- HiddenDegree/Cap21Rows36.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_36
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_37
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_38

-- HiddenDegree/Cap21Rows6.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_6
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_7
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_8
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_9
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_10
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.row_11

-- HiddenDegree/Cap21Tables.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.masks_valid

-- HiddenDegree/Cap22Rows0.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_0
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_1
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_2
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_5

-- HiddenDegree/Cap22Rows12.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_12
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_13
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_14
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_15
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_16
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_17

-- HiddenDegree/Cap22Rows18.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_18
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_19
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_20
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_21
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_22
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_23

-- HiddenDegree/Cap22Rows24.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_24
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_25
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_26
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_27
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_28
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_29

-- HiddenDegree/Cap22Rows30.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_30
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_31
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_32
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_33
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_34
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_35

-- HiddenDegree/Cap22Rows36.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_36
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_37
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_38
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_39

-- HiddenDegree/Cap22Rows6.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_6
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_7
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_8
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_9
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_10
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.row_11

-- HiddenDegree/Cap22Tables.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.masks_valid

-- HiddenDegree/Cap23Rows0.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_0
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_1
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_2
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_4

-- HiddenDegree/Cap23Rows10.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_10
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_11
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_12
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_13
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_14

-- HiddenDegree/Cap23Rows15.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_15
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_16
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_17
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_18
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_19

-- HiddenDegree/Cap23Rows20.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_20
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_21
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_22
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_23
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_24

-- HiddenDegree/Cap23Rows25.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_25
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_26
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_27
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_28
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_29

-- HiddenDegree/Cap23Rows30.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_30
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_31
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_32
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_33
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_34

-- HiddenDegree/Cap23Rows35.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_35
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_36
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_37
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_38
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_39

-- HiddenDegree/Cap23Rows40.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_40
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_41
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_42
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_43
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_44

-- HiddenDegree/Cap23Rows45.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_45
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_46
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_47

-- HiddenDegree/Cap23Rows5.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_5
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_6
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_7
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_8
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.row_9

-- HiddenDegree/Cap23Tables.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.masks_valid

-- HiddenDegree/Cap24Rows0.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_0_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_0_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_0_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_0_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_0_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_1_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_1_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_1_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_1_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_1_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_2_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_2_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_2_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_2_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_2_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_3_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_3_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_3_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_3_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_3_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_3

-- HiddenDegree/Cap24Rows12.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_12_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_12_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_12_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_12_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_12_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_12
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_13_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_13_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_13_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_13_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_13_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_13
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_14_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_14_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_14_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_14_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_14_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_14
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_15_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_15_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_15_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_15_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_15_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_15

-- HiddenDegree/Cap24Rows16.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_16_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_16_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_16_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_16_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_16_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_16
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_17_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_17_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_17_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_17_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_17_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_17
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_18_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_18_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_18_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_18_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_18_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_18
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_19_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_19_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_19_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_19_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_19_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_19

-- HiddenDegree/Cap24Rows20.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_20_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_20_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_20_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_20_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_20_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_20
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_21_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_21_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_21_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_21_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_21_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_21
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_22_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_22_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_22_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_22_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_22_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_22
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_23_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_23_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_23_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_23_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_23_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_23

-- HiddenDegree/Cap24Rows24.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_24_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_24_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_24_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_24_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_24_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_24
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_25_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_25_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_25_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_25_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_25_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_25
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_26_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_26_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_26_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_26_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_26_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_26
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_27_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_27_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_27_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_27_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_27_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_27

-- HiddenDegree/Cap24Rows28.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_28_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_28_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_28_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_28_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_28_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_28
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_29_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_29_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_29_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_29_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_29_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_29
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_30_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_30_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_30_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_30_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_30_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_30
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_31_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_31_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_31_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_31_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_31_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_31

-- HiddenDegree/Cap24Rows32.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_32_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_32_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_32_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_32_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_32_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_32
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_33_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_33_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_33_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_33_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_33_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_33
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_34_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_34_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_34_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_34_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_34_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_34
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_35_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_35_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_35_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_35_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_35_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_35

-- HiddenDegree/Cap24Rows36.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_36_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_36_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_36_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_36_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_36_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_36
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_37_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_37_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_37_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_37_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_37_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_37
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_38_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_38_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_38_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_38_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_38_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_38
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_39_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_39_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_39_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_39_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_39_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_39

-- HiddenDegree/Cap24Rows4.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_4_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_4_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_4_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_4_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_4_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_4
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_5_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_5_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_5_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_5_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_5_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_5
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_6_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_6_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_6_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_6_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_6_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_6
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_7_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_7_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_7_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_7_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_7_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_7

-- HiddenDegree/Cap24Rows40.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_40_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_40_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_40_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_40_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_40_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_40
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_41_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_41_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_41_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_41_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_41_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_41
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_42_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_42_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_42_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_42_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_42_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_42
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_43_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_43_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_43_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_43_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_43_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_43

-- HiddenDegree/Cap24Rows44.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_44_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_44_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_44_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_44_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_44_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_44
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_45_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_45_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_45_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_45_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_45_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_45
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_46_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_46_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_46_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_46_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_46_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_46
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_47_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_47_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_47_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_47_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_47_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_47

-- HiddenDegree/Cap24Rows48.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_48_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_48_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_48_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_48_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_48_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_48

-- HiddenDegree/Cap24Rows8.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_8_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_8_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_8_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_8_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_8_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_8
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_9_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_9_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_9_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_9_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_9_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_9
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_10_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_10_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_10_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_10_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_10_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_10
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_11_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_11_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_11_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_11_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_11_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.row_11

-- HiddenDegree/Cap24Tables.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.masks_valid

-- HiddenDegree/Cap25Rows0.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_0_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_0_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_0_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_0_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_0_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_1_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_1_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_1_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_1_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_1_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_2_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_2_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_2_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_2_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_2_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_2

-- HiddenDegree/Cap25Rows12.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_12_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_12_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_12_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_12_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_12_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_12
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_13_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_13_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_13_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_13_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_13_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_13
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_14_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_14_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_14_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_14_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_14_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_14

-- HiddenDegree/Cap25Rows15.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_15_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_15_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_15_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_15_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_15_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_15
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_16_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_16_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_16_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_16_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_16_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_16
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_17_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_17_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_17_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_17_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_17_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_17

-- HiddenDegree/Cap25Rows18.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_18_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_18_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_18_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_18_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_18_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_18
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_19_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_19_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_19_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_19_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_19_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_19
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_20_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_20_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_20_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_20_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_20_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_20

-- HiddenDegree/Cap25Rows21.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_21_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_21_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_21_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_21_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_21_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_21
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_22_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_22_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_22_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_22_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_22_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_22
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_23_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_23_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_23_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_23_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_23_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_23

-- HiddenDegree/Cap25Rows24.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_24_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_24_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_24_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_24_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_24_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_24
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_25_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_25_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_25_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_25_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_25_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_25
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_26_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_26_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_26_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_26_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_26_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_26

-- HiddenDegree/Cap25Rows27.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_27_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_27_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_27_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_27_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_27_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_27
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_28_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_28_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_28_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_28_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_28_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_28
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_29_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_29_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_29_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_29_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_29_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_29

-- HiddenDegree/Cap25Rows3.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_3_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_3_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_3_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_3_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_3_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_4_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_4_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_4_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_4_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_4_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_4
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_5_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_5_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_5_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_5_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_5_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_5

-- HiddenDegree/Cap25Rows30.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_30_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_30_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_30_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_30_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_30_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_30
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_31_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_31_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_31_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_31_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_31_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_31
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_32_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_32_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_32_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_32_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_32_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_32

-- HiddenDegree/Cap25Rows33.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_33_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_33_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_33_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_33_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_33_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_33
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_34_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_34_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_34_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_34_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_34_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_34
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_35_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_35_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_35_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_35_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_35_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_35

-- HiddenDegree/Cap25Rows36.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_36_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_36_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_36_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_36_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_36_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_36
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_37_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_37_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_37_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_37_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_37_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_37
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_38_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_38_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_38_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_38_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_38_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_38

-- HiddenDegree/Cap25Rows39.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_39_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_39_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_39_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_39_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_39_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_39
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_40_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_40_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_40_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_40_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_40_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_40
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_41_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_41_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_41_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_41_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_41_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_41

-- HiddenDegree/Cap25Rows42.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_42_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_42_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_42_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_42_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_42_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_42
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_43_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_43_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_43_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_43_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_43_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_43
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_44_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_44_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_44_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_44_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_44_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_44

-- HiddenDegree/Cap25Rows45.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_45_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_45_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_45_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_45_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_45_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_45
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_46_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_46_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_46_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_46_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_46_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_46
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_47_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_47_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_47_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_47_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_47_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_47

-- HiddenDegree/Cap25Rows48.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_48_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_48_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_48_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_48_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_48_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_48
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_49_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_49_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_49_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_49_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_49_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_49
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_50_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_50_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_50_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_50_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_50_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_50

-- HiddenDegree/Cap25Rows51.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_51_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_51_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_51_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_51_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_51_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_51

-- HiddenDegree/Cap25Rows6.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_6_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_6_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_6_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_6_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_6_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_6
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_7_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_7_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_7_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_7_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_7_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_7
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_8_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_8_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_8_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_8_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_8_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_8

-- HiddenDegree/Cap25Rows9.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_9_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_9_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_9_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_9_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_9_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_9
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_10_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_10_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_10_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_10_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_10_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_10
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_11_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_11_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_11_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_11_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_11_part_4
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.row_11

-- HiddenDegree/Cap25Tables.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.masks_valid

-- HiddenDegree/Cap26Assembly.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.chain
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.rows

-- HiddenDegree/Cap26Closure.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.close_row
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.stable
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.contained
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.certificate

-- HiddenDegree/Cap26Lookup.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.masks_valid

-- HiddenDegree/Cap26Merge.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.merge_piece

-- HiddenDegree/Cap26Rows0.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_0_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_0_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_0_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_0_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_1_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_1_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_1_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_1_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_2_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_2_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_2_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_2_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_3_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_3_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_3_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_3_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_3

-- HiddenDegree/Cap26Rows12.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_12_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_12_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_12_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_12_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_12
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_13_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_13_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_13_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_13_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_13

-- HiddenDegree/Cap26Rows14.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_14_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_14_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_14_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_14_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_14
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_15_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_15_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_15_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_15_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_15
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_16_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_16_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_16_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_16_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_16

-- HiddenDegree/Cap26Rows17.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_17_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_17_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_17_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_17_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_17
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_18_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_18_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_18_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_18_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_18
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_19_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_19_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_19_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_19_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_19

-- HiddenDegree/Cap26Rows20.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_20_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_20_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_20_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_20_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_20
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_21_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_21_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_21_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_21_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_21
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_22_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_22_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_22_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_22_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_22

-- HiddenDegree/Cap26Rows23.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_23_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_23_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_23_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_23_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_23
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_24_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_24_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_24_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_24_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_24
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_25_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_25_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_25_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_25_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_25

-- HiddenDegree/Cap26Rows26.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_26_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_26_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_26_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_26_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_26
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_27_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_27_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_27_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_27_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_27

-- HiddenDegree/Cap26Rows28.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_28_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_28_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_28_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_28_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_28
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_29_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_29_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_29_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_29_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_29

-- HiddenDegree/Cap26Rows30.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_30_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_30_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_30_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_30_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_30
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_31_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_31_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_31_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_31_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_31

-- HiddenDegree/Cap26Rows32.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_32_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_32_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_32_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_32_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_32
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_33_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_33_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_33_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_33_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_33

-- HiddenDegree/Cap26Rows34.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_34_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_34_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_34_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_34_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_34
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_35_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_35_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_35_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_35_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_35

-- HiddenDegree/Cap26Rows36.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_36_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_36_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_36_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_36_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_36
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_37_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_37_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_37_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_37_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_37

-- HiddenDegree/Cap26Rows38.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_38_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_38_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_38_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_38_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_38
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_39_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_39_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_39_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_39_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_39

-- HiddenDegree/Cap26Rows4.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_4_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_4_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_4_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_4_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_4
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_5_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_5_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_5_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_5_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_5
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_6_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_6_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_6_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_6_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_6
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_7_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_7_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_7_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_7_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_7

-- HiddenDegree/Cap26Rows40.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_40_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_40_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_40_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_40_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_40
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_41_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_41_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_41_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_41_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_41

-- HiddenDegree/Cap26Rows42.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_42_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_42

-- HiddenDegree/Cap26Rows43.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_43_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_43

-- HiddenDegree/Cap26Rows44.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_44_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_44

-- HiddenDegree/Cap26Rows45.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_45_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_45

-- HiddenDegree/Cap26Rows46.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_46_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_46

-- HiddenDegree/Cap26Rows47.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_47_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_47

-- HiddenDegree/Cap26Rows48.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_48_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_48

-- HiddenDegree/Cap26Rows49.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_49_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_49

-- HiddenDegree/Cap26Rows50.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_50_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_50

-- HiddenDegree/Cap26Rows51.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_51_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_51

-- HiddenDegree/Cap26Rows52.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_52_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_52

-- HiddenDegree/Cap26Rows53.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_53_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_53

-- HiddenDegree/Cap26Rows54.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_0_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_0_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_1_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_1_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_2_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_2_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_3_a
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_3_b
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_54_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_54

-- HiddenDegree/Cap26Rows8.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_8_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_8_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_8_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_8_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_8
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_9_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_9_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_9_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_9_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_9
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_10_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_10_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_10_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_10_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_10
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_11_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_11_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_11_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentySix.group_11_3
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.row_11

-- HiddenDegree/CapNineteenCompact.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapNineteenCompact.c19p0Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapNineteenCompact.c19p0Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapNineteenCompact.c19p0Lower
#private_axioms HiddenDegree.Enumeration.Projected.CapNineteenCompact.c19p1Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapNineteenCompact.c19p1Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapNineteenCompact.c19p1Lower
#print axioms HiddenDegree.Enumeration.Projected.CapNineteenCompact.cap_19

-- HiddenDegree/CappedTerminal.lean
#print axioms HiddenDegree.Enumeration.moving_spec
#print axioms HiddenDegree.Enumeration.terminal_costs_iff
#print axioms HiddenDegree.Enumeration.minimum_terminal
#print axioms HiddenDegree.Enumeration.smaller_cap

-- HiddenDegree/CapsNineToTwelve.lean
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c9p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c9p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c9p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c9p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c9p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c9p1Lower
#print axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.cap_9
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c10p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c10p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c10p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c10p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c10p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c10p1Lower
#print axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.cap_10
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c11p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c11p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c11p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c11p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c11p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c11p1Lower
#print axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.cap_11
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c12p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c12p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c12p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c12p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c12p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.c12p1Lower
#print axioms HiddenDegree.Enumeration.Packed.CapsNineToTwelve.cap_12

-- HiddenDegree/CapsSeventeenToEighteen.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c17p0Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c17p0Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c17p0Lower
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c17p1Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c17p1Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c17p1Lower
#print axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.cap_17
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c18p0Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c18p0Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c18p0Lower
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c18p1Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c18p1Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.c18p1Lower
#print axioms HiddenDegree.Enumeration.Projected.CapsSeventeenToEighteen.cap_18

-- HiddenDegree/CapsThirteenToSixteen.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c13p0Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c13p0Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c13p0Lower
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c13p1Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c13p1Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c13p1Lower
#print axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.cap_13
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c14p0Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c14p0Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c14p0Lower
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c14p1Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c14p1Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c14p1Lower
#print axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.cap_14
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c15p0Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c15p0Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c15p0Lower
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c15p1Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c15p1Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c15p1Lower
#print axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.cap_15
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c16p0Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c16p0Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c16p0Lower
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c16p1Cert
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c16p1Upper
#private_axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.c16p1Lower
#print axioms HiddenDegree.Enumeration.Projected.CapsThirteenToSixteen.cap_16

-- HiddenDegree/CapTwenty.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwenty.certificate
#print axioms HiddenDegree.Enumeration.Projected.CapTwenty.cap_20

-- HiddenDegree/CapTwentyFive.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.abstract_rows
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.rows
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.stable_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.stable_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.stable_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.stable_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.stable_part_4
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.stable
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.contained
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.certificate
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.cap_25
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFive.spectrum_count

-- HiddenDegree/CapTwentyFour.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.abstract_rows
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.rows
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.stable_part_0
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.stable_part_1
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.stable_part_2
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.stable_part_3
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.stable_part_4
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.stable
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.contained
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.certificate
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyFour.cap_24

-- HiddenDegree/CapTwentyOne.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.chain
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.rows
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.stable
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.contained
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.certificate
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyOne.cap_21

-- HiddenDegree/CapTwentySix.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.cap_26

-- HiddenDegree/CapTwentySixCounts.lean
#print axioms HiddenDegree.Enumeration.Projected.CapTwentySix.spectrum_count

-- HiddenDegree/CapTwentyThree.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.abstract_rows
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.rows
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.stable
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.contained
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.certificate
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyThree.cap_23

-- HiddenDegree/CapTwentyTwo.lean
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.abstract_rows
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.rows
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.stable
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.contained
#private_axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.certificate
#print axioms HiddenDegree.Enumeration.Projected.CapTwentyTwo.cap_22

-- HiddenDegree/CensusLarge.lean
#print axioms HiddenDegree.Enumeration.Projected.Census.row_25
#print axioms HiddenDegree.Enumeration.Projected.Census.row_26

-- HiddenDegree/CensusMedium.lean
#print axioms HiddenDegree.Enumeration.Projected.Census.row_19
#print axioms HiddenDegree.Enumeration.Projected.Census.row_20
#print axioms HiddenDegree.Enumeration.Projected.Census.row_21
#print axioms HiddenDegree.Enumeration.Projected.Census.row_22
#print axioms HiddenDegree.Enumeration.Projected.Census.row_23
#print axioms HiddenDegree.Enumeration.Projected.Census.row_24

-- HiddenDegree/CensusSmall.lean
#print axioms HiddenDegree.Enumeration.Projected.Census.row_1
#print axioms HiddenDegree.Enumeration.Projected.Census.row_2
#print axioms HiddenDegree.Enumeration.Projected.Census.row_3
#print axioms HiddenDegree.Enumeration.Projected.Census.row_4
#print axioms HiddenDegree.Enumeration.Projected.Census.row_5
#print axioms HiddenDegree.Enumeration.Projected.Census.row_6
#print axioms HiddenDegree.Enumeration.Projected.Census.row_7
#print axioms HiddenDegree.Enumeration.Projected.Census.row_8
#print axioms HiddenDegree.Enumeration.Projected.Census.row_9
#print axioms HiddenDegree.Enumeration.Projected.Census.row_10
#print axioms HiddenDegree.Enumeration.Projected.Census.row_11
#print axioms HiddenDegree.Enumeration.Projected.Census.row_12
#print axioms HiddenDegree.Enumeration.Projected.Census.row_13
#print axioms HiddenDegree.Enumeration.Projected.Census.row_14
#print axioms HiddenDegree.Enumeration.Projected.Census.row_15
#print axioms HiddenDegree.Enumeration.Projected.Census.row_16
#print axioms HiddenDegree.Enumeration.Projected.Census.row_17
#print axioms HiddenDegree.Enumeration.Projected.Census.row_18

-- HiddenDegree/CertificateArithmetic.lean
#print axioms HiddenDegree.CertificateArithmetic.tour_certificate
#print axioms HiddenDegree.CertificateArithmetic.computed_formula
#print axioms HiddenDegree.CertificateArithmetic.certificate_bounds
#print axioms HiddenDegree.CertificateArithmetic.prefix_bound
#private_axioms HiddenDegree.CertificateArithmetic.check_row
#print axioms HiddenDegree.CertificateArithmetic.six_computed_values

-- HiddenDegree/ChoiceCut11.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_11_0
#print axioms HiddenDegree.CutChoiceCheck.group_11_0
#print axioms HiddenDegree.CutChoiceCheck.extrema_11

-- HiddenDegree/ChoiceCut12.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_12_0
#print axioms HiddenDegree.CutChoiceCheck.group_12_0
#print axioms HiddenDegree.CutChoiceCheck.extrema_12

-- HiddenDegree/ChoiceCut13.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_13_0
#print axioms HiddenDegree.CutChoiceCheck.group_13_0
#print axioms HiddenDegree.CutChoiceCheck.extrema_13

-- HiddenDegree/ChoiceCut14.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_14_0
#print axioms HiddenDegree.CutChoiceCheck.group_14_0
#print axioms HiddenDegree.CutChoiceCheck.extrema_14

-- HiddenDegree/ChoiceCut15.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_15_0
#print axioms HiddenDegree.CutChoiceCheck.group_15_0
#print axioms HiddenDegree.CutChoiceCheck.extrema_15

-- HiddenDegree/ChoiceCut16.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_16_0
#print axioms HiddenDegree.CutChoiceCheck.group_16_0
#print axioms HiddenDegree.CutChoiceCheck.extrema_16

-- HiddenDegree/ChoiceCut17.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_17_0
#print axioms HiddenDegree.CutChoiceCheck.group_17_0
#print axioms HiddenDegree.CutChoiceCheck.extrema_17

-- HiddenDegree/ChoiceCut18.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_18_0
#private_axioms HiddenDegree.CutChoiceCheck.checked_18_1
#print axioms HiddenDegree.CutChoiceCheck.group_18_0
#print axioms HiddenDegree.CutChoiceCheck.extrema_18

-- HiddenDegree/ChoiceCut19.lean
#print axioms HiddenDegree.CutChoiceCheck.extrema_19

-- HiddenDegree/ChoiceCut19Group0.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_19_0
#private_axioms HiddenDegree.CutChoiceCheck.checked_19_1
#print axioms HiddenDegree.CutChoiceCheck.group_19_0

-- HiddenDegree/ChoiceCut19Group2.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_19_2
#private_axioms HiddenDegree.CutChoiceCheck.checked_19_3
#print axioms HiddenDegree.CutChoiceCheck.group_19_2

-- HiddenDegree/ChoiceCut20.lean
#print axioms HiddenDegree.CutChoiceCheck.extrema_20

-- HiddenDegree/ChoiceCut20Group0.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_20_0
#private_axioms HiddenDegree.CutChoiceCheck.checked_20_1
#print axioms HiddenDegree.CutChoiceCheck.group_20_0

-- HiddenDegree/ChoiceCut20Group2.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_20_2
#private_axioms HiddenDegree.CutChoiceCheck.checked_20_3
#print axioms HiddenDegree.CutChoiceCheck.group_20_2

-- HiddenDegree/ChoiceCut20Group4.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_20_4
#private_axioms HiddenDegree.CutChoiceCheck.checked_20_5
#print axioms HiddenDegree.CutChoiceCheck.group_20_4

-- HiddenDegree/ChoiceCut20Group6.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_20_6
#private_axioms HiddenDegree.CutChoiceCheck.checked_20_7
#print axioms HiddenDegree.CutChoiceCheck.group_20_6

-- HiddenDegree/ChoiceCut21.lean
#print axioms HiddenDegree.CutChoiceCheck.extrema_21

-- HiddenDegree/ChoiceCut21Group0.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_0
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_1
#print axioms HiddenDegree.CutChoiceCheck.group_21_0

-- HiddenDegree/ChoiceCut21Group10.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_10
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_11
#print axioms HiddenDegree.CutChoiceCheck.group_21_10

-- HiddenDegree/ChoiceCut21Group12.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_12
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_13
#print axioms HiddenDegree.CutChoiceCheck.group_21_12

-- HiddenDegree/ChoiceCut21Group14.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_14
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_15
#print axioms HiddenDegree.CutChoiceCheck.group_21_14

-- HiddenDegree/ChoiceCut21Group2.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_2
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_3
#print axioms HiddenDegree.CutChoiceCheck.group_21_2

-- HiddenDegree/ChoiceCut21Group4.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_4
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_5
#print axioms HiddenDegree.CutChoiceCheck.group_21_4

-- HiddenDegree/ChoiceCut21Group6.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_6
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_7
#print axioms HiddenDegree.CutChoiceCheck.group_21_6

-- HiddenDegree/ChoiceCut21Group8.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_8
#private_axioms HiddenDegree.CutChoiceCheck.checked_21_9
#print axioms HiddenDegree.CutChoiceCheck.group_21_8

-- HiddenDegree/ChoiceCut22.lean
#print axioms HiddenDegree.CutChoiceCheck.extrema_22

-- HiddenDegree/ChoiceCut22Group0.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_0
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_1
#print axioms HiddenDegree.CutChoiceCheck.group_22_0

-- HiddenDegree/ChoiceCut22Group10.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_10
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_11
#print axioms HiddenDegree.CutChoiceCheck.group_22_10

-- HiddenDegree/ChoiceCut22Group12.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_12
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_13
#print axioms HiddenDegree.CutChoiceCheck.group_22_12

-- HiddenDegree/ChoiceCut22Group14.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_14
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_15
#print axioms HiddenDegree.CutChoiceCheck.group_22_14

-- HiddenDegree/ChoiceCut22Group16.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_16
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_17
#print axioms HiddenDegree.CutChoiceCheck.group_22_16

-- HiddenDegree/ChoiceCut22Group18.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_18
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_19
#print axioms HiddenDegree.CutChoiceCheck.group_22_18

-- HiddenDegree/ChoiceCut22Group2.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_2
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_3
#print axioms HiddenDegree.CutChoiceCheck.group_22_2

-- HiddenDegree/ChoiceCut22Group20.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_20
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_21
#print axioms HiddenDegree.CutChoiceCheck.group_22_20

-- HiddenDegree/ChoiceCut22Group22.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_22
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_23
#print axioms HiddenDegree.CutChoiceCheck.group_22_22

-- HiddenDegree/ChoiceCut22Group24.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_24
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_25
#print axioms HiddenDegree.CutChoiceCheck.group_22_24

-- HiddenDegree/ChoiceCut22Group26.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_26
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_27
#print axioms HiddenDegree.CutChoiceCheck.group_22_26

-- HiddenDegree/ChoiceCut22Group28.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_28
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_29
#print axioms HiddenDegree.CutChoiceCheck.group_22_28

-- HiddenDegree/ChoiceCut22Group30.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_30
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_31
#print axioms HiddenDegree.CutChoiceCheck.group_22_30

-- HiddenDegree/ChoiceCut22Group4.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_4
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_5
#print axioms HiddenDegree.CutChoiceCheck.group_22_4

-- HiddenDegree/ChoiceCut22Group6.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_6
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_7
#print axioms HiddenDegree.CutChoiceCheck.group_22_6

-- HiddenDegree/ChoiceCut22Group8.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_8
#private_axioms HiddenDegree.CutChoiceCheck.checked_22_9
#print axioms HiddenDegree.CutChoiceCheck.group_22_8

-- HiddenDegree/ChoiceCut9.lean
#private_axioms HiddenDegree.CutChoiceCheck.checked_9_0
#print axioms HiddenDegree.CutChoiceCheck.group_9_0
#print axioms HiddenDegree.CutChoiceCheck.extrema_9

-- HiddenDegree/CollapseComparison.lean
#print axioms HiddenDegree.CollapseComparison.original_realizable
#print axioms HiddenDegree.CollapseComparison.enlarged_realizable
#print axioms HiddenDegree.CollapseComparison.minimum_attained
#print axioms HiddenDegree.CollapseComparison.old_lower
#print axioms HiddenDegree.CollapseComparison.old_exact
#print axioms HiddenDegree.CollapseComparison.new_upper
#print axioms HiddenDegree.CollapseComparison.start_le_cost_end
#print axioms HiddenDegree.CollapseComparison.label_le_travel
#print axioms HiddenDegree.CollapseComparison.new_lower
#print axioms HiddenDegree.CollapseComparison.relative_collapse

-- HiddenDegree/CollapseEuler.lean
#private_axioms HiddenDegree.CollapseEuler.emission_paired
#private_axioms HiddenDegree.CollapseEuler.paired_length
#private_axioms HiddenDegree.CollapseEuler.paired_closed
#private_axioms HiddenDegree.CollapseEuler.original_by_leaves
#print axioms HiddenDegree.CollapseEuler.before_even_parameter
#print axioms HiddenDegree.CollapseEuler.before_odd_parameter
#private_axioms HiddenDegree.CollapseEuler.crossings_cons
#private_axioms HiddenDegree.CollapseEuler.crossings_parity
#private_axioms HiddenDegree.CollapseEuler.sum_add
#private_axioms HiddenDegree.CollapseEuler.edge_cuts
#private_axioms HiddenDegree.CollapseEuler.cuts_le_length
#private_axioms HiddenDegree.CollapseEuler.cardinal_inclusion
#private_axioms HiddenDegree.CollapseEuler.mem_requirements
#private_axioms HiddenDegree.CollapseEuler.req_nodup
#private_axioms HiddenDegree.CollapseEuler.req_length
#private_axioms HiddenDegree.CollapseEuler.tags_as_steps
#private_axioms HiddenDegree.CollapseEuler.required_crosses
#private_axioms HiddenDegree.CollapseEuler.required_visited
#private_axioms HiddenDegree.CollapseEuler.cut_lower
#print axioms HiddenDegree.CollapseEuler.before_odd_lower

-- HiddenDegree/CollapseFamily.lean
#print axioms HiddenDegree.CollapseFamily.mem_oddNumbers
#print axioms HiddenDegree.CollapseFamily.mem_twoPoleLabels
#print axioms HiddenDegree.CollapseFamily.mem_original
#print axioms HiddenDegree.CollapseFamily.mem_core
#print axioms HiddenDegree.CollapseFamily.mem_hiddenRow
#print axioms HiddenDegree.CollapseFamily.original_heights
#print axioms HiddenDegree.CollapseFamily.enlarged_heights
#print axioms HiddenDegree.CollapseFamily.no_mixed_edge
#print axioms HiddenDegree.CollapseFamily.original_component
#print axioms HiddenDegree.CollapseFamily.private_witness
#private_axioms HiddenDegree.CollapseFamily.original_subset
#private_axioms HiddenDegree.CollapseFamily.hidden_path
#print axioms HiddenDegree.CollapseFamily.original_hidden_component
#print axioms HiddenDegree.CollapseFamily.hidden_reachable_after
#print axioms HiddenDegree.CollapseFamily.enlarged_component
#print axioms HiddenDegree.CollapseFamily.largest_actual_count
#print axioms HiddenDegree.CollapseFamily.primitive
#private_axioms HiddenDegree.CollapseFamily.length_append
#private_axioms HiddenDegree.CollapseFamily.joinRoutes
#private_axioms HiddenDegree.CollapseFamily.subroute
#private_axioms HiddenDegree.CollapseFamily.sublane
#private_axioms HiddenDegree.CollapseFamily.joinLanes
#private_axioms HiddenDegree.CollapseFamily.oneStep
#private_axioms HiddenDegree.CollapseFamily.edgeLane
#private_axioms HiddenDegree.CollapseFamily.arithmeticLane
#private_axioms HiddenDegree.CollapseFamily.mem_enlarged
#private_axioms HiddenDegree.CollapseFamily.coreLane
#private_axioms HiddenDegree.CollapseFamily.rowLane
#print axioms HiddenDegree.CollapseFamily.post_insertion_tour
#print axioms HiddenDegree.CollapseFamily.post_insertion_actual_tour
#print axioms HiddenDegree.CollapseFamily.even_entry_tour

-- HiddenDegree/CollapseLower.lean
#private_axioms HiddenDegree.CollapseLower.mem_spokeTags
#private_axioms HiddenDegree.CollapseLower.spoke_nodup
#private_axioms HiddenDegree.CollapseLower.sum_prices
#private_axioms HiddenDegree.CollapseLower.required_shape
#private_axioms HiddenDegree.CollapseLower.step_price
#print axioms HiddenDegree.CollapseLower.before_quadratic

-- HiddenDegree/CollapseRate.lean
#print axioms HiddenDegree.PolynomialConsequences.even_ratio_le
#print axioms HiddenDegree.PolynomialConsequences.comparison_asymptotic

-- HiddenDegree/CompulsoryCrossings.lean
#print axioms HiddenDegree.Walk.witnessCost_attained
#print axioms HiddenDegree.Walk.witnessCost_le
#print axioms HiddenDegree.Walk.witnessCost_double
#print axioms HiddenDegree.Walk.bill_positive
#print axioms HiddenDegree.Walk.compulsory_lower_bound
#print axioms HiddenDegree.Walk.shortest_interval_contained
#print axioms HiddenDegree.Walk.compulsory_gap

-- HiddenDegree/CompulsoryEntryTravel.lean
#print axioms HiddenDegree.CompulsoryEntryTravel.internal_labels
#print axioms HiddenDegree.CompulsoryEntryTravel.minimum_open

-- HiddenDegree/ContinuousAlternation.lean
#print axioms HiddenDegree.ContinuousTurns.turn_directions
#print axioms HiddenDegree.ContinuousTurns.crossing_congr
#print axioms HiddenDegree.ContinuousTurns.trace_endpoints

-- HiddenDegree/ContinuousBranches.lean
#print axioms HiddenDegree.ContinuousBranches.branch
#private_axioms HiddenDegree.ContinuousBranches.glue
#print axioms HiddenDegree.ContinuousBranches.ordered
#print axioms HiddenDegree.ContinuousBranches.global_profile

-- HiddenDegree/ContinuousEventLevels.lean
#print axioms HiddenDegree.ContinuousTurns.finite_at_level
#private_axioms HiddenDegree.ContinuousTurns.at_level
#private_axioms HiddenDegree.ContinuousTurns.split_counts
#print axioms HiddenDegree.ContinuousTurns.local_counts
#print axioms HiddenDegree.ContinuousTurns.midpoint_and_jump
#print axioms HiddenDegree.ContinuousTurns.total_jump_charge
#print axioms HiddenDegree.ContinuousTurns.continuous_walk

-- HiddenDegree/ContinuousMatching.lean
#private_axioms HiddenDegree.ContinuousTurns.wide
#print axioms HiddenDegree.ContinuousTurns.cut_profile
#print axioms HiddenDegree.ContinuousTurns.matching

-- HiddenDegree/ContinuousPolarity.lean
#print axioms HiddenDegree.ContinuousTurns.endpoint_kinds
#print axioms HiddenDegree.ContinuousTurns.gap_indices
#print axioms HiddenDegree.ContinuousTurns.adjacent_ne
#print axioms HiddenDegree.ContinuousTurns.simple_critical_turn

-- HiddenDegree/ContinuousRealization.lean
#print axioms HiddenDegree.ContinuousTurns.alternating_values
#print axioms HiddenDegree.ContinuousTurns.multiple_turns

-- HiddenDegree/ContinuousTurns.lean
#print axioms HiddenDegree.ContinuousTurns.on_gaps
#print axioms HiddenDegree.ContinuousTurns.mem_turnSet
#print axioms HiddenDegree.ContinuousTurns.turns_le_degree
#print axioms HiddenDegree.ContinuousTurns.divergent_polynomial
#print axioms HiddenDegree.ContinuousTurns.polynomial_cost
#print axioms HiddenDegree.ContinuousTurns.upper
#print axioms HiddenDegree.ContinuousTurns.attained

-- HiddenDegree/CountHalves.lean
#print axioms HiddenDegree.Enumeration.Projected.ParallelCount.split_sweep
#print axioms HiddenDegree.Enumeration.Projected.ParallelCount.split25

-- HiddenDegree/CriticalEightBatch0.lean
#print axioms HiddenDegree.CriticalRankWords.eight_batch_0

-- HiddenDegree/CriticalEightBatch108.lean
#print axioms HiddenDegree.CriticalRankWords.eight_batch_108

-- HiddenDegree/CriticalEightBatch144.lean
#print axioms HiddenDegree.CriticalRankWords.eight_batch_144

-- HiddenDegree/CriticalEightBatch180.lean
#print axioms HiddenDegree.CriticalRankWords.eight_batch_180

-- HiddenDegree/CriticalEightBatch216.lean
#print axioms HiddenDegree.CriticalRankWords.eight_batch_216

-- HiddenDegree/CriticalEightBatch252.lean
#print axioms HiddenDegree.CriticalRankWords.eight_batch_252

-- HiddenDegree/CriticalEightBatch36.lean
#print axioms HiddenDegree.CriticalRankWords.eight_batch_36

-- HiddenDegree/CriticalEightBatch72.lean
#print axioms HiddenDegree.CriticalRankWords.eight_batch_72

-- HiddenDegree/CriticalGapPolynomial.lean
#print axioms HiddenDegree.CriticalGapPolynomial.node_succ
#print axioms HiddenDegree.CriticalGapPolynomial.node_monotone
#print axioms HiddenDegree.CriticalGapPolynomial.criticalFactor_monic
#print axioms HiddenDegree.CriticalGapPolynomial.criticalFactor_degree
#print axioms HiddenDegree.CriticalGapPolynomial.derivative_primitive
#print axioms HiddenDegree.CriticalGapPolynomial.gapPolynomial_derivative
#print axioms HiddenDegree.CriticalGapPolynomial.gapPolynomial_degree
#print axioms HiddenDegree.CriticalGapPolynomial.gapPolynomial_critical_iff
#print axioms HiddenDegree.CriticalGapPolynomial.valueGap_eq_zero_iff
#print axioms HiddenDegree.CriticalGapPolynomial.continuous_node
#private_axioms HiddenDegree.CriticalGapPolynomial.continuous_factor_coeff
#print axioms HiddenDegree.CriticalGapPolynomial.continuous_node_value
#print axioms HiddenDegree.CriticalGapPolynomial.continuous_valueGap

-- HiddenDegree/CriticalJumps.lean
#print axioms HiddenDegree.CriticalLevels.mem_criticalPreimages
#private_axioms HiddenDegree.CriticalLevels.mass_split
#private_axioms HiddenDegree.CriticalLevels.branch_change
#private_axioms HiddenDegree.CriticalLevels.open_change
#print axioms HiddenDegree.CriticalLevels.polynomial_jump_bound
#print axioms HiddenDegree.CriticalLevels.total_critical_mass_le
#print axioms HiddenDegree.CriticalLevels.sum_height_changes_le_degree

-- HiddenDegree/CriticalLevels.lean
#print axioms HiddenDegree.CriticalLevels.mem_openFiber
#print axioms HiddenDegree.CriticalLevels.card_between_split
#print axioms HiddenDegree.CriticalLevels.openFiber_split
#print axioms HiddenDegree.CriticalLevels.monotone_branch
#print axioms HiddenDegree.CriticalLevels.count_on_branch

-- HiddenDegree/CriticalMatching.lean
#print axioms HiddenDegree.CriticalMatching.nextLive_length
#print axioms HiddenDegree.CriticalMatching.closedAt_length
#print axioms HiddenDegree.CriticalMatching.final_height
#print axioms HiddenDegree.CriticalMatching.counted_events
#print axioms HiddenDegree.CriticalMatching.birth_counts
#print axioms HiddenDegree.CriticalMatching.death_levels
#print axioms HiddenDegree.CriticalMatching.intervals_strict
#print axioms HiddenDegree.CriticalMatching.odd_matching
#print axioms HiddenDegree.CriticalMatching.alternating_of_sorted
#print axioms HiddenDegree.CriticalMatching.order_critical_values
#print axioms HiddenDegree.CriticalMatching.event_levels_succ
#print axioms HiddenDegree.CriticalMatching.even_matching

-- HiddenDegree/CriticalOrder1.lean
#private_axioms HiddenDegree.CriticalRankWords.spatial_1
#print axioms HiddenDegree.CriticalRankWords.direct_1
#print axioms HiddenDegree.CriticalRankWords.graph_1

-- HiddenDegree/CriticalOrder2.lean
#private_axioms HiddenDegree.CriticalRankWords.spatial_2
#print axioms HiddenDegree.CriticalRankWords.direct_2
#print axioms HiddenDegree.CriticalRankWords.graph_2

-- HiddenDegree/CriticalOrder3.lean
#private_axioms HiddenDegree.CriticalRankWords.spatial_3
#print axioms HiddenDegree.CriticalRankWords.direct_3
#print axioms HiddenDegree.CriticalRankWords.graph_3

-- HiddenDegree/CriticalOrder4.lean
#private_axioms HiddenDegree.CriticalRankWords.spatial_4
#print axioms HiddenDegree.CriticalRankWords.direct_4
#print axioms HiddenDegree.CriticalRankWords.graph_4

-- HiddenDegree/CriticalOrder5.lean
#private_axioms HiddenDegree.CriticalRankWords.spatial_5
#print axioms HiddenDegree.CriticalRankWords.direct_5
#print axioms HiddenDegree.CriticalRankWords.graph_5

-- HiddenDegree/CriticalOrder6.lean
#private_axioms HiddenDegree.CriticalRankWords.spatial_6
#print axioms HiddenDegree.CriticalRankWords.direct_6
#print axioms HiddenDegree.CriticalRankWords.graph_6

-- HiddenDegree/CriticalOrder7.lean
#private_axioms HiddenDegree.CriticalRankWords.spatial_7
#print axioms HiddenDegree.CriticalRankWords.direct_7
#print axioms HiddenDegree.CriticalRankWords.graph_7

-- HiddenDegree/CriticalOrder8.lean
#private_axioms HiddenDegree.CriticalRankWords.spatial_8
#print axioms HiddenDegree.CriticalRankWords.direct_8
#private_axioms HiddenDegree.CriticalRankWords.affordable_iff
#private_axioms HiddenDegree.CriticalRankWords.fastTable_eq
#print axioms HiddenDegree.CriticalRankWords.graph_8

-- HiddenDegree/CriticalOrderCensus.lean
#print axioms HiddenDegree.CriticalRankWords.agrees
#print axioms HiddenDegree.CriticalRankWords.spectra_iff
#print axioms HiddenDegree.CriticalRankWords.card_thirty_eight
#print axioms HiddenDegree.CriticalRankWords.first_degree
#print axioms HiddenDegree.CriticalRankWords.all_signed_counts_valid

-- HiddenDegree/CriticalOrderCounts.lean
#print axioms HiddenDegree.CriticalRankWords.encoded_bit
#print axioms HiddenDegree.CriticalRankWords.bounded_of_code
#print axioms HiddenDegree.CriticalRankWords.through_succ
#print axioms HiddenDegree.CriticalRankWords.mem_direct
#print axioms HiddenDegree.CriticalRankWords.all_bounded
#print axioms HiddenDegree.CriticalRankWords.comparison

-- HiddenDegree/CriticalOrderGraph.lean
#print axioms HiddenDegree.CriticalOrderGraph.mem_table
#private_axioms HiddenDegree.CriticalOrderGraph.steps_le_cost
#print axioms HiddenDegree.CriticalOrderGraph.sound
#print axioms HiddenDegree.CriticalOrderGraph.complete
#print axioms HiddenDegree.CriticalOrderGraph.polynomial_iff

-- HiddenDegree/CriticalOrderSlices.lean
#print axioms HiddenDegree.CriticalRankWords.extensions_append
#print axioms HiddenDegree.CriticalRankWords.tail_split
#print axioms HiddenDegree.CriticalRankWords.spatial_eight

-- HiddenDegree/CriticalOrderSupports.lean
#private_axioms HiddenDegree.CriticalRankWords.counts_code_iff
#print axioms HiddenDegree.CriticalRankWords.threshold
#print axioms HiddenDegree.CriticalRankWords.first_occurrence
#print axioms HiddenDegree.CriticalRankWords.direct_census

-- HiddenDegree/CriticalRankWords.lean
#print axioms HiddenDegree.CriticalRankWords.real_ranks
#print axioms HiddenDegree.CriticalRankWords.lift_mono
#print axioms HiddenDegree.CriticalRankWords.lift_lower
#print axioms HiddenDegree.CriticalRankWords.lower_lift
#print axioms HiddenDegree.CriticalRankWords.lift_ne
#print axioms HiddenDegree.CriticalRankWords.compatible_map
#print axioms HiddenDegree.CriticalRankWords.allowed_iff
#private_axioms HiddenDegree.CriticalRankWords.extend_iff
#private_axioms HiddenDegree.CriticalRankWords.inserted
#print axioms HiddenDegree.CriticalRankWords.words_iff

-- HiddenDegree/CriticalValueRealization.lean
#private_axioms HiddenDegree.CriticalValueRealization.direction_sq
#private_axioms HiddenDegree.CriticalValueRealization.direction_step
#private_axioms HiddenDegree.CriticalValueRealization.derivative_sign
#print axioms HiddenDegree.CriticalValueRealization.signed_increment
#private_axioms HiddenDegree.CriticalValueRealization.orient_increments
#print axioms HiddenDegree.CriticalValueRealization.realize_nontrivial
#print axioms HiddenDegree.CriticalValueRealization.davis

-- HiddenDegree/Cut8Group0.lean
#print axioms HiddenDegree.FiniteCutUpper.cut_8_0
#print axioms HiddenDegree.FiniteCutUpper.cut_8_1
#print axioms HiddenDegree.FiniteCutUpper.cut_8_2
#print axioms HiddenDegree.FiniteCutUpper.cut_8_3

-- HiddenDegree/Cut8Group4.lean
#print axioms HiddenDegree.FiniteCutUpper.cut_8_4
#print axioms HiddenDegree.FiniteCutUpper.cut_8_5
#print axioms HiddenDegree.FiniteCutUpper.cut_8_6
#print axioms HiddenDegree.FiniteCutUpper.cut_8_7

-- HiddenDegree/CutBlocks.lean
#print axioms HiddenDegree.FiniteCutUpper.eval_mono
#print axioms HiddenDegree.FiniteCutUpper.fast_sound
#print axioms HiddenDegree.FiniteCutUpper.blocks

-- HiddenDegree/CutChoiceBounds.lean
#print axioms HiddenDegree.CutChoiceBounds.retains
#private_axioms HiddenDegree.CutChoiceBounds.measured
#print axioms HiddenDegree.CutChoiceBounds.bound
#print axioms HiddenDegree.CutChoiceBounds.bound_both

-- HiddenDegree/CutChoiceCache.lean
#print axioms HiddenDegree.CutChoiceCheck.cached_eq
#print axioms HiddenDegree.CutChoiceCheck.certify_cached

-- HiddenDegree/CutChoiceCheck.lean
#print axioms HiddenDegree.CutChoiceCheck.certify
#print axioms HiddenDegree.CutChoiceCheck.all_sets

-- HiddenDegree/CutChoiceColumns.lean
#print axioms HiddenDegree.CutChoiceColumns.locate
#print axioms HiddenDegree.CutChoiceColumns.choice_bit
#print axioms HiddenDegree.CutChoiceColumns.columns

-- HiddenDegree/CutEnvelopePruning.lean
#print axioms HiddenDegree.CutEnvelopePruning.fixed_price
#print axioms HiddenDegree.CutEnvelopePruning.fixed_cut
#print axioms HiddenDegree.CutEnvelopePruning.permits
#print axioms HiddenDegree.CutEnvelopePruning.bounds
#print axioms HiddenDegree.CutEnvelopePruning.still_possible

-- HiddenDegree/CutExactRow.lean
#print axioms HiddenDegree.FiniteCutUpper.exact_of_upper

-- HiddenDegree/CutExtremaTable.lean
#private_axioms HiddenDegree.FiniteCutUpper.extrema_1
#private_axioms HiddenDegree.FiniteCutUpper.extrema_2
#private_axioms HiddenDegree.FiniteCutUpper.extrema_3
#private_axioms HiddenDegree.FiniteCutUpper.extrema_4
#private_axioms HiddenDegree.FiniteCutUpper.extrema_5
#private_axioms HiddenDegree.FiniteCutUpper.extrema_6
#private_axioms HiddenDegree.FiniteCutUpper.extrema_7
#print axioms HiddenDegree.FiniteCutUpper.sharp_through_twenty_two
#print axioms HiddenDegree.FiniteCutUpper.published_columns

-- HiddenDegree/CutGreatest.lean
#private_axioms HiddenDegree.FiniteCutUpper.realizes
#print axioms HiddenDegree.FiniteCutUpper.bounds_list
#print axioms HiddenDegree.FiniteCutUpper.greatest
#print axioms HiddenDegree.FiniteCutUpper.charging_and_sum

-- HiddenDegree/CutMultiplicity.lean
#print axioms HiddenDegree.Walk.shortest_witness_endpoints
#print axioms HiddenDegree.Walk.independentWitnessCost_eq_sum_crossings

-- HiddenDegree/CutParallelCoverage.lean
#print axioms HiddenDegree.CutParallelCoverage.address_bit
#print axioms HiddenDegree.CutParallelCoverage.cover
#print axioms HiddenDegree.CutParallelCoverage.universal
#print axioms HiddenDegree.CutParallelCoverage.exceptional_iff
#print axioms HiddenDegree.CutParallelCoverage.chunk

-- HiddenDegree/CutParallelGates.lean
#private_axioms HiddenDegree.CutParallelGates.reject_bit
#print axioms HiddenDegree.CutParallelGates.gate_iff
#print axioms HiddenDegree.CutParallelGates.full_bit
#print axioms HiddenDegree.CutParallelGates.wire_bit

-- HiddenDegree/CutParallelTally.lean
#print axioms HiddenDegree.CutParallelTally.carry_eq
#print axioms HiddenDegree.CutParallelTally.read_add
#print axioms HiddenDegree.CutParallelTally.read_sum
#print axioms HiddenDegree.CutParallelTally.read_atCut
#print axioms HiddenDegree.CutParallelTally.passes

-- HiddenDegree/CutParallelWords.lean
#private_axioms HiddenDegree.CutParallelWords.half_adder
#print axioms HiddenDegree.CutParallelWords.read_increment
#print axioms HiddenDegree.CutParallelWords.read_shifted
#print axioms HiddenDegree.CutParallelWords.read_equal
#print axioms HiddenDegree.CutParallelWords.read_above

-- HiddenDegree/CutRadius8.lean
#private_axioms HiddenDegree.FiniteCutUpper.upperSets_8_cover
#print axioms HiddenDegree.FiniteCutUpper.cut_radius_8

-- HiddenDegree/CutTableWitnesses.lean
#private_axioms HiddenDegree.CutTableWitnesses.row_1_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_2_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_3_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_4_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_5_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_6_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_7_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_8_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_9_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_10_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_11_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_12_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_13_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_14_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_15_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_16_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_17_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_18_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_19_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_20_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_21_ok
#private_axioms HiddenDegree.CutTableWitnesses.row_22_ok
#print axioms HiddenDegree.CutTableWitnesses.checked_table
#private_axioms HiddenDegree.CutTableWitnesses.Witness.sound
#print axioms HiddenDegree.CutTableWitnesses.mathematical_values

-- HiddenDegree/CutWitnessCertificate.lean
#private_axioms HiddenDegree.CutWitnessCertificate.reached
#print axioms HiddenDegree.CutWitnessCertificate.verified
#print axioms HiddenDegree.CutWitnessCertificate.sum_eq
#print axioms HiddenDegree.CutWitnessCertificate.crossing_eq
#print axioms HiddenDegree.CutWitnessCertificate.geometry

-- HiddenDegree/Dilation.lean
#print axioms HiddenDegree.Dilation.emissions_scale
#print axioms HiddenDegree.Dilation.length_scale
#print axioms HiddenDegree.Dilation.endpoint_scale
#print axioms HiddenDegree.Dilation.scaled_vertices
#private_axioms HiddenDegree.Dilation.scale_support
#print axioms HiddenDegree.Dilation.scale_representative
#print axioms HiddenDegree.Dilation.scaled_real
#print axioms HiddenDegree.Dilation.degree_dilation

-- HiddenDegree/DilationCoefficient.lean
#print axioms HiddenDegree.Dilation.peak_scale
#print axioms HiddenDegree.Dilation.coefficient_dilation

-- HiddenDegree/DoubledCovering.lean
#print axioms HiddenDegree.DoubledCovering.route

-- HiddenDegree/DoubledTraversal.lean
#private_axioms HiddenDegree.DoubledTraversal.insertExcursion
#print axioms HiddenDegree.DoubledTraversal.cover

-- HiddenDegree/DoubledTreeBill.lean
#print axioms HiddenDegree.DoubledTreeBill.vertexSum_mono
#print axioms HiddenDegree.DoubledTreeBill.vertexSum_six
#print axioms HiddenDegree.DoubledTreeBill.travel_error
#print axioms HiddenDegree.DoubledTreeBill.travel_asymptotic

-- HiddenDegree/ElementaryDegreeBounds.lean
#print axioms HiddenDegree.ElementaryDegreeBounds.covering
#print axioms HiddenDegree.ElementaryDegreeBounds.odd_degree
#print axioms HiddenDegree.ElementaryDegreeBounds.even_degree
#print axioms HiddenDegree.ElementaryDegreeBounds.all_caps
#print axioms HiddenDegree.ElementaryDegreeBounds.numerical_upper
#print axioms HiddenDegree.ElementaryDegreeBounds.eventual_upper
#print axioms HiddenDegree.ElementaryDegreeBounds.coefficients

-- HiddenDegree/EmptyCap.lean
#print axioms HiddenDegree.PolynomialFibers.positive_count_in_spectrum
#print axioms HiddenDegree.PolynomialFibers.capped_zero_empty
#print axioms HiddenDegree.PolynomialFibers.extremalDegree_zero

-- HiddenDegree/EntryExample.lean
#print axioms HiddenDegree.EntryExample.augmented_peak
#private_axioms HiddenDegree.EntryExample.odd
#private_axioms HiddenDegree.EntryExample.root
#private_axioms HiddenDegree.EntryExample.reached
#private_axioms HiddenDegree.EntryExample.count_eq
#print axioms HiddenDegree.EntryExample.original_degree
#private_axioms HiddenDegree.EntryExample.even_adm
#print axioms HiddenDegree.EntryExample.alternative_entry
#print axioms HiddenDegree.EntryExample.augmented_degree
#print axioms HiddenDegree.EntryExample.internal_new
#print axioms HiddenDegree.EntryExample.positive_with_alternatives

-- HiddenDegree/EntryRates.lean
#print axioms HiddenDegree.EntryRates.bloom_sisask
#print axioms HiddenDegree.EntryRates.raghavan

-- HiddenDegree/EntryTranslation.lean
#print axioms HiddenDegree.EntryTranslation.at_five

-- HiddenDegree/EulerMultiset.lean
#private_axioms HiddenDegree.EulerMultiset.incidence_add
#private_axioms HiddenDegree.EulerMultiset.incidence_cons
#private_axioms HiddenDegree.EulerMultiset.toggle
#private_axioms HiddenDegree.EulerMultiset.used_boundary
#private_axioms HiddenDegree.EulerMultiset.remaining_boundary
#private_axioms HiddenDegree.EulerMultiset.join_endpoints
#private_axioms HiddenDegree.EulerMultiset.circuit_through
#private_axioms HiddenDegree.EulerMultiset.splice
#print axioms HiddenDegree.EulerMultiset.circuit
#private_axioms HiddenDegree.EulerMultiset.match_boundary
#private_axioms HiddenDegree.EulerMultiset.reduce_pairs
#print axioms HiddenDegree.EulerMultiset.augmented_circuit

-- HiddenDegree/EvenArcCover.lean
#private_axioms HiddenDegree.ArcCover.positive_arcs
#print axioms HiddenDegree.ArcCover.even_cost_sets_equal
#print axioms HiddenDegree.ArcCover.even_postman_minimum

-- HiddenDegree/EvenLeafDegree.lean
#print axioms HiddenDegree.LeafColumns.E_test
#private_axioms HiddenDegree.LeafColumns.extra_length
#private_axioms HiddenDegree.LeafColumns.extra_support
#private_axioms HiddenDegree.LeafColumns.concat_cost
#print axioms HiddenDegree.LeafColumns.append_four
#print axioms HiddenDegree.LeafColumns.attaining_walk
#print axioms HiddenDegree.LeafColumns.realized_even
#print axioms HiddenDegree.LeafColumns.even_formula

-- HiddenDegree/EvenLeafGeometry.lean
#print axioms HiddenDegree.LeafColumns.even_sizes_iff
#print axioms HiddenDegree.LeafColumns.vertex_E
#print axioms HiddenDegree.LeafColumns.center_leaf
#print axioms HiddenDegree.LeafColumns.clique_E
#print axioms HiddenDegree.LeafColumns.entry_E
#private_axioms HiddenDegree.LeafColumns.odd_transition
#print axioms HiddenDegree.LeafColumns.mandatory_spoke

-- HiddenDegree/EvenLeafLower.lean
#print axioms HiddenDegree.LeafColumns.mem_E
#print axioms HiddenDegree.LeafColumns.shifted_E
#print axioms HiddenDegree.LeafColumns.even_columns
#private_axioms HiddenDegree.LeafColumns.singled
#print axioms HiddenDegree.LeafColumns.distinguished_singleton
#print axioms HiddenDegree.LeafColumns.entry_lower

-- HiddenDegree/EvenShadow.lean
#print axioms HiddenDegree.EvenShadow.mem_translated
#print axioms HiddenDegree.EvenShadow.mem_internal
#private_axioms HiddenDegree.EvenShadow.doubled
#print axioms HiddenDegree.EvenShadow.same_component
#print axioms HiddenDegree.EvenShadow.shadow_realizable
#private_axioms HiddenDegree.EvenShadow.enter_adm
#private_axioms HiddenDegree.EvenShadow.enter_cost
#private_axioms HiddenDegree.EvenShadow.enter_emits
#private_axioms HiddenDegree.EvenShadow.from_even
#private_axioms HiddenDegree.EvenShadow.reaches_terminal
#private_axioms HiddenDegree.EvenShadow.interior_data
#private_axioms HiddenDegree.EvenShadow.unpack
#print axioms HiddenDegree.EvenShadow.entry_data
#private_axioms HiddenDegree.EvenShadow.weight_edges
#print axioms HiddenDegree.EvenShadow.distance_attained
#print axioms HiddenDegree.EvenShadow.distance_le_tree
#private_axioms HiddenDegree.EvenShadow.length_append
#private_axioms HiddenDegree.EvenShadow.valid_path
#private_axioms HiddenDegree.EvenShadow.enter_support
#print axioms HiddenDegree.EvenShadow.augment_accessible
#print axioms HiddenDegree.EvenShadow.viable_iff
#print axioms HiddenDegree.EvenShadow.entryDistance_le_tree
#print axioms HiddenDegree.EvenShadow.augmented_degree_upper
#print axioms HiddenDegree.EvenShadow.entry_degree_upper
#print axioms HiddenDegree.EvenShadow.same_internal_edges
#private_axioms HiddenDegree.EvenShadow.height_le
#private_axioms HiddenDegree.EvenShadow.witness_le_radius
#print axioms HiddenDegree.EvenShadow.omitted_at_entry
#private_axioms HiddenDegree.EvenShadow.even_witness_lower
#print axioms HiddenDegree.EvenShadow.exists_viable
#print axioms HiddenDegree.EvenShadow.minimum_entry_trace
#print axioms HiddenDegree.EvenShadow.uniform_shadow_bounds
#print axioms HiddenDegree.EvenShadow.odd_comparison_uniform

-- HiddenDegree/EvenTarget62.lean
#print axioms HiddenDegree.EvenTarget62.attaining_walk
#print axioms HiddenDegree.EvenTarget62.degree

-- HiddenDegree/EvenTarget62Walk.lean
#private_axioms HiddenDegree.EvenTarget62.flags
#private_axioms HiddenDegree.EvenTarget62.present
#private_axioms HiddenDegree.EvenTarget62.steps
#print axioms HiddenDegree.EvenTarget62.optimal_walk
#print axioms HiddenDegree.EvenTarget62.tour_realizes

-- HiddenDegree/EventProfile.lean
#private_axioms HiddenDegree.EventProfile.weightSum_replicate
#private_axioms HiddenDegree.EventProfile.event_weights_before
#print axioms HiddenDegree.EventProfile.walkProfile_event_balance
#print axioms HiddenDegree.EventProfile.emitted_iff_profile
#print axioms HiddenDegree.EventProfile.profile_mem_emissions

-- HiddenDegree/EventSides.lean
#print axioms HiddenDegree.EventSides.exclusive_of_finite
#print axioms HiddenDegree.EventSides.exclusive
#private_axioms HiddenDegree.EventSides.branch_left
#private_axioms HiddenDegree.EventSides.branch_right
#private_axioms HiddenDegree.EventSides.charges
#print axioms HiddenDegree.EventSides.local_branch_for
#print axioms HiddenDegree.EventSides.local_branch

-- HiddenDegree/EventTrace.lean
#print axioms HiddenDegree.EventSides.trace_three_for
#print axioms HiddenDegree.EventSides.trace_three

-- HiddenDegree/ExactCut10.lean
#print axioms HiddenDegree.FiniteCutUpper.extrema_10

-- HiddenDegree/ExactCut8.lean
#print axioms HiddenDegree.FiniteCutUpper.extrema_8

-- HiddenDegree/ExactMaximum.lean
#print axioms HiddenDegree.Enumeration.Projected.wrong_parity
#print axioms HiddenDegree.Enumeration.Projected.strict_peak
#print axioms HiddenDegree.Enumeration.Projected.missing_at_odd
#print axioms HiddenDegree.Enumeration.Projected.csv_odd
#print axioms HiddenDegree.Enumeration.Projected.csv_even

-- HiddenDegree/ExcursionCosts.lean
#private_axioms HiddenDegree.CollapseFamily.end_le
#private_axioms HiddenDegree.CollapseFamily.rising
#private_axioms HiddenDegree.CollapseFamily.falling
#private_axioms HiddenDegree.CollapseFamily.excursion
#private_axioms HiddenDegree.CollapseFamily.append_excursion
#print axioms HiddenDegree.CollapseFamily.three_excursions
#print axioms HiddenDegree.CollapseFamily.even_entry_maximum

-- HiddenDegree/External/Brouwer.lean
#private_axioms brouwer_sum_div
#print axioms TT.Ilt_def
#print axioms TT.Ilt_keyprop
#print axioms size_bound_key
#print axioms size_bound_in
#print axioms size_bound_out
#print axioms exists_subseq_constant_of_finite_image
#print axioms constant_index_set_nonempty
#print axioms dominant_coords_tend_to_zero
#print axioms tendsto_diam_to_zero
#print axioms f_coords_ge_z_coords
#print axioms Brouwer

-- HiddenDegree/External/Scarf.lean
#print axioms injOn_sdiff
#print axioms IndexedLOrder.Nonempty_of_Dominant
#print axioms IndexedLOrder.Dominant_of_subset
#print axioms IndexedLOrder.Dominant_of_supset
#print axioms IndexedLOrder.keylemma_of_dominant
#print axioms IndexedLOrder.card_le_of_domiant
#print axioms IndexedLOrder.empty_Dominant
#print axioms IndexedLOrder.sigma_nonempty_of_room
#print axioms IndexedLOrder.isCell_of_door
#print axioms IndexedLOrder.isRoom_of_Door
#print axioms IndexedLOrder.room_is_not_door
#print axioms IndexedLOrder.outsidedoor_singleton
#print axioms IndexedLOrder.outsidedoor_is_singleton
#print axioms IndexedLOrder.m_element_is_maximal
#print axioms IndexedLOrder.sublemma_3_1
#print axioms IndexedLOrder.sublemma_3_2
#print axioms IndexedLOrder.M_sets_disjoint
#print axioms IndexedLOrder.m_element_not_in_tau
#print axioms IndexedLOrder.odoor_index_in_pair
#print axioms IndexedLOrder.maximal_element_unique
#print axioms IndexedLOrder.idoor_determines_element
#print axioms IndexedLOrder.internal_door_two_rooms
#print axioms IndexedLOrder.not_colorful_of_TypedNC
#print axioms IndexedLOrder.NC_of_TNC
#print axioms IndexedLOrder.Finset.eq_of_mem_of_card_one
#print axioms IndexedLOrder.room_of_colorful
#print axioms IndexedLOrder.NC_of_outsidedoor
#print axioms IndexedLOrder.NC_or_C_of_door
#print axioms IndexedLOrder.NCtype_of_door
#print axioms IndexedLOrder.isTypedNC_of_isNearlyColorful_of_isDoorof_isTypedNC
#print axioms IndexedLOrder.card_of_NCcell
#print axioms IndexedLOrder.image_subset_of_NCdoor
#print axioms IndexedLOrder.image_erase_eq_erase_image_of_unique
#print axioms IndexedLOrder.three_collision_card_bound
#print axioms IndexedLOrder.image_erase_collision_preserves
#print axioms IndexedLOrder.collision_door_valid
#print axioms IndexedLOrder.doors_of_NCroom
#print axioms IndexedLOrder.dbcount_outside_door'
#print axioms IndexedLOrder.dbcount_outside_door_odd
#print axioms IndexedLOrder.fiber_size_internal_door
#print axioms IndexedLOrder.dbcount_internal_door_even
#print axioms IndexedLOrder.NC_of_NCdoor
#print axioms IndexedLOrder.firber2_doors_NCroom
#print axioms IndexedLOrder.dbcount_NCroom
#print axioms IndexedLOrder.parity_lemma
#print axioms Finset.card_filter_filter_neg
#print axioms IndexedLOrder.typed_colorful_room_odd
#print axioms IndexedLOrder.Scarf

-- HiddenDegree/ExtremalCoefficients.lean
#private_axioms HiddenDegree.ExtremalCoefficients.odd_bound
#print axioms HiddenDegree.ExtremalCoefficients.upper_eventually
#print axioms HiddenDegree.ExtremalCoefficients.main

-- HiddenDegree/ExtremalWitnesses.lean
#private_axioms HiddenDegree.ExtremalWitnesses.fingerprint_cons
#private_axioms HiddenDegree.ExtremalWitnesses.mem_choices
#private_axioms HiddenDegree.ExtremalWitnesses.checker_sound
#private_axioms HiddenDegree.ExtremalWitnesses.odd_ok
#private_axioms HiddenDegree.ExtremalWitnesses.even_ok
#private_axioms HiddenDegree.ExtremalWitnesses.fingerprint_congr
#print axioms HiddenDegree.ExtremalWitnesses.odd_witness
#print axioms HiddenDegree.ExtremalWitnesses.even_witness
#print axioms HiddenDegree.ExtremalWitnesses.odd_optimal
#print axioms HiddenDegree.ExtremalWitnesses.even_optimal
#print axioms HiddenDegree.ExtremalWitnesses.evenCertificate_sound

-- HiddenDegree/FiberComponents.lean
#print axioms HiddenDegree.PolynomialFibers.discrete_fiber
#print axioms HiddenDegree.PolynomialFibers.fiber_component
#print axioms HiddenDegree.PolynomialFibers.no_fiber_identifications

-- HiddenDegree/FigureOne.lean
#private_axioms HiddenDegree.FigureOne.offsets
#private_axioms HiddenDegree.FigureOne.distinguish
#private_axioms HiddenDegree.FigureOne.catalogue
#print axioms HiddenDegree.FigureOne.coordinate
#private_axioms HiddenDegree.FigureOne.group_of
#print axioms HiddenDegree.FigureOne.injective
#print axioms HiddenDegree.FigureOne.vertex_table
#private_axioms HiddenDegree.FigureOne.edge_indices
#print axioms HiddenDegree.FigureOne.edge_table
#print axioms HiddenDegree.FigureOne.drawn_labels

-- HiddenDegree/FigureTwo.lean
#print axioms HiddenDegree.FigureTwo.before_walk
#print axioms HiddenDegree.FigureTwo.after_walk
#print axioms HiddenDegree.FigureTwo.after_actual_counts
#print axioms HiddenDegree.FigureTwo.original_formal_heights
#print axioms HiddenDegree.FigureTwo.enlarged_formal_heights
#print axioms HiddenDegree.FigureTwo.original_root_component
#print axioms HiddenDegree.FigureTwo.original_lower_component
#print axioms HiddenDegree.FigureTwo.enlarged_connected
#print axioms HiddenDegree.FigureTwo.compulsory_121
#print axioms HiddenDegree.FigureTwo.opens_121
#print axioms HiddenDegree.FigureTwo.mem_edges
#print axioms HiddenDegree.FigureTwo.added_edges
#print axioms HiddenDegree.FigureTwo.largest_label
#print axioms HiddenDegree.FigureTwo.tree_certificate

-- HiddenDegree/FigureTwoMinimum.lean
#private_axioms HiddenDegree.FigureTwo.checkOn
#private_axioms HiddenDegree.FigureTwo.checkPairs
#print axioms HiddenDegree.FigureTwo.before_lower_bound
#print axioms HiddenDegree.FigureTwo.before_exact_minimum

-- HiddenDegree/FigureTwoSamples.lean
#print axioms HiddenDegree.CollapseComparison.panelC_verified

-- HiddenDegree/FigureTwoTree.lean
#print axioms HiddenDegree.FigureTwo.doubled_tree_edges
#print axioms HiddenDegree.FigureTwo.doubled_tree_support
#print axioms HiddenDegree.FigureTwo.doubled_tree_polynomial

-- HiddenDegree/FiniteCutSmall.lean
#print axioms HiddenDegree.FiniteCutUpper.radius_one
#print axioms HiddenDegree.FiniteCutUpper.radius_two
#print axioms HiddenDegree.FiniteCutUpper.radius_three
#print axioms HiddenDegree.FiniteCutUpper.radius_four
#print axioms HiddenDegree.FiniteCutUpper.radius_five
#print axioms HiddenDegree.FiniteCutUpper.radius_six
#print axioms HiddenDegree.FiniteCutUpper.radius_seven
#print axioms HiddenDegree.FiniteCutUpper.first_seven

-- HiddenDegree/FiniteCutUpper.lean
#print axioms HiddenDegree.FiniteCutUpper.price_eq
#print axioms HiddenDegree.FiniteCutUpper.eval_sound
#print axioms HiddenDegree.FiniteCutUpper.fixed_sound
#print axioms HiddenDegree.FiniteCutUpper.check_sound
#print axioms HiddenDegree.FiniteCutUpper.universal

-- HiddenDegree/FiniteEnumeration.lean
#print axioms HiddenDegree.Enumeration.next_mask
#print axioms HiddenDegree.Enumeration.follow_endpoint
#print axioms HiddenDegree.Enumeration.follow_cost
#print axioms HiddenDegree.Enumeration.follow_mask
#print axioms HiddenDegree.Enumeration.initial_run_mask
#print axioms HiddenDegree.Enumeration.legal_iff
#print axioms HiddenDegree.Enumeration.states_iff
#print axioms HiddenDegree.Enumeration.terminal_iff
#print axioms HiddenDegree.Enumeration.cost_upward
#print axioms HiddenDegree.Enumeration.terminal_degree_upward

-- HiddenDegree/FiniteEnvelope.lean
#print axioms HiddenDegree.FiniteEnvelope.mem_sums
#private_axioms HiddenDegree.FiniteEnvelope.mixed
#private_axioms HiddenDegree.FiniteEnvelope.represented
#print axioms HiddenDegree.FiniteEnvelope.subset_envelope
#print axioms HiddenDegree.FiniteEnvelope.necessary
#private_axioms HiddenDegree.FiniteEnvelope.even_formal
#print axioms HiddenDegree.FiniteEnvelope.sufficient
#print axioms HiddenDegree.FiniteEnvelope.largest_iff
#print axioms HiddenDegree.FiniteEnvelope.bill_fixed
#print axioms HiddenDegree.FiniteEnvelope.maximum_bill

-- HiddenDegree/FiniteLowerCertificate.lean
#print axioms HiddenDegree.Enumeration.Packed.spectrum_of_terminal
#print axioms HiddenDegree.Enumeration.Packed.lower_of_first
#print axioms HiddenDegree.Enumeration.Packed.checked_lower

-- HiddenDegree/FiniteUpperCertificate.lean
#print axioms HiddenDegree.Enumeration.Packed.checkClosed_sound
#print axioms HiddenDegree.Enumeration.Packed.upper_sound
#print axioms HiddenDegree.Enumeration.Packed.degree_upper
#print axioms HiddenDegree.Enumeration.Packed.extremal_upper

-- HiddenDegree/FiniteWitnessBridges.lean
#private_axioms HiddenDegree.ExtremalWitnesses.Travel.occurs
#private_axioms HiddenDegree.ExtremalWitnesses.Travel.traversed
#print axioms HiddenDegree.ExtremalWitnesses.Travel.even_traverses
#print axioms HiddenDegree.ExtremalWitnesses.Travel.odd_traverses

-- HiddenDegree/FiniteWitnessGraphs.lean
#print axioms HiddenDegree.ExtremalWitnesses.odd_vertices
#print axioms HiddenDegree.ExtremalWitnesses.even_vertices
#print axioms HiddenDegree.ExtremalWitnesses.edge_membership
#print axioms HiddenDegree.ExtremalWitnesses.even_graph
#print axioms HiddenDegree.ExtremalWitnesses.odd_graph
#private_axioms HiddenDegree.ExtremalWitnesses.regular_emit
#private_axioms HiddenDegree.ExtremalWitnesses.emitted_pair
#private_axioms HiddenDegree.ExtremalWitnesses.visit
#print axioms HiddenDegree.ExtremalWitnesses.odd_forced
#print axioms HiddenDegree.ExtremalWitnesses.even_forced

-- HiddenDegree/FiniteWitnessTravel.lean
#private_axioms HiddenDegree.ExtremalWitnesses.Travel.triangle
#private_axioms HiddenDegree.ExtremalWitnesses.Travel.straight
#print axioms HiddenDegree.ExtremalWitnesses.Travel.via
#private_axioms HiddenDegree.ExtremalWitnesses.Travel.total_add
#private_axioms HiddenDegree.ExtremalWitnesses.Travel.total_le
#private_axioms HiddenDegree.ExtremalWitnesses.Travel.length_exact
#print axioms HiddenDegree.ExtremalWitnesses.Travel.open_lower
#print axioms HiddenDegree.ExtremalWitnesses.Travel.even_positive_length
#print axioms HiddenDegree.ExtremalWitnesses.Travel.odd_closed_length

-- HiddenDegree/FiniteWitnessTrees.lean
#private_axioms HiddenDegree.ExtremalWitnesses.Trees.ball_reaches
#private_axioms HiddenDegree.ExtremalWitnesses.Trees.tree
#print axioms HiddenDegree.ExtremalWitnesses.Trees.even_tree
#print axioms HiddenDegree.ExtremalWitnesses.Trees.odd_tree

-- HiddenDegree/ForcedCuts.lean
#print axioms HiddenDegree.Walk.smallest_witness_interval
#private_axioms HiddenDegree.Walk.mem_tag_step
#print axioms HiddenDegree.Walk.forced_crossing_step

-- HiddenDegree/FourEntryDegrees.lean
#private_axioms HiddenDegree.FourEntryFamily.checks
#private_axioms HiddenDegree.FourEntryFamily.lower_one
#private_axioms HiddenDegree.FourEntryFamily.scaled
#private_axioms HiddenDegree.FourEntryFamily.unscale
#print axioms HiddenDegree.FourEntryFamily.odd_minimum
#print axioms HiddenDegree.FourEntryFamily.open_minimum
#print axioms HiddenDegree.FourEntryFamily.degrees

-- HiddenDegree/FourEntryFamily.lean
#print axioms HiddenDegree.FourEntryFamily.odd_support
#print axioms HiddenDegree.FourEntryFamily.odd_real
#print axioms HiddenDegree.FourEntryFamily.formal
#print axioms HiddenDegree.FourEntryFamily.component
#print axioms HiddenDegree.FourEntryFamily.edges
#print axioms HiddenDegree.FourEntryFamily.no_new_sum
#print axioms HiddenDegree.FourEntryFamily.fresh
#print axioms HiddenDegree.FourEntryFamily.unchanged
#print axioms HiddenDegree.FourEntryFamily.forced

-- HiddenDegree/FourEntryTree.lean
#private_axioms HiddenDegree.FourEntryFamily.distinct
#private_axioms HiddenDegree.FourEntryFamily.inject
#private_axioms HiddenDegree.FourEntryFamily.surject
#print axioms HiddenDegree.FourEntryFamily.tree
#print axioms HiddenDegree.FourEntryFamily.distance_four
#print axioms HiddenDegree.FourEntryFamily.weights_four
#print axioms HiddenDegree.FourEntryFamily.private_branches

-- HiddenDegree/GapRealization.lean
#print axioms HiddenDegree.GapRealization.gapTotal_pos
#print axioms HiddenDegree.GapRealization.continuous_normalizedGaps
#print axioms HiddenDegree.GapRealization.prescribed_gap_ratios

-- HiddenDegree/GlobalWitness.lean
#print axioms HiddenDegree.GlobalWitness.packing
#private_axioms HiddenDegree.GlobalWitness.sum_disjoint_le
#print axioms HiddenDegree.GlobalWitness.tent_budgets
#print axioms HiddenDegree.GlobalWitness.cost_inequalities
#print axioms HiddenDegree.GlobalWitness.envelope_maximum
#print axioms HiddenDegree.GlobalWitness.coefficient_bound

-- HiddenDegree/GridBands.lean
#print axioms HiddenDegree.GridBands.band
#print axioms HiddenDegree.GridBands.recover_sum
#private_axioms HiddenDegree.GridBands.snake_injective
#print axioms HiddenDegree.GridBands.unique_double
#print axioms HiddenDegree.GridBands.unique_adjacent
#print axioms HiddenDegree.GridBands.center_zero
#print axioms HiddenDegree.GridBands.travel_step
#print axioms HiddenDegree.GridBands.travel
#print axioms HiddenDegree.GridBands.middle_band
#print axioms HiddenDegree.GridBands.mixed_bands

-- HiddenDegree/GridCap.lean
#print axioms HiddenDegree.GridCap.grid_size
#print axioms HiddenDegree.GridCap.radius_formula
#print axioms HiddenDegree.GridCap.size_le_radius
#print axioms HiddenDegree.GridCap.cap_le_envelope
#print axioms HiddenDegree.GridCap.bracket
#print axioms HiddenDegree.GridCap.ratio_bound

-- HiddenDegree/GridEncoding.lean
#print axioms HiddenDegree.GridEncoding.pack_formula
#print axioms HiddenDegree.GridEncoding.pack_add
#print axioms HiddenDegree.GridEncoding.unpack
#private_axioms HiddenDegree.GridEncoding.pack_lt
#print axioms HiddenDegree.GridEncoding.encode_formula
#print axioms HiddenDegree.GridEncoding.encode_lt
#print axioms HiddenDegree.GridEncoding.pair_data
#print axioms HiddenDegree.GridEncoding.distance_identity
#print axioms HiddenDegree.GridEncoding.distance_of_sum
#private_axioms HiddenDegree.GridEncoding.coord_bound
#print axioms HiddenDegree.GridEncoding.neighbor_distance
#print axioms HiddenDegree.GridEncoding.doubled_unique
#print axioms HiddenDegree.GridEncoding.adjacent_unique

-- HiddenDegree/GridExtremum.lean
#print axioms HiddenDegree.GridExtremum.at_cap
#print axioms HiddenDegree.GridExtremum.lower
#print axioms HiddenDegree.GridExtremum.logarithmic
#print axioms HiddenDegree.GridExtremum.theorem_six_two

-- HiddenDegree/GridPath.lean
#private_axioms HiddenDegree.GridPath.reflect_lt
#private_axioms HiddenDegree.GridPath.reflect_twice
#private_axioms HiddenDegree.GridPath.layer
#print axioms HiddenDegree.GridPath.origin
#print axioms HiddenDegree.GridPath.covers
#print axioms HiddenDegree.GridPath.bijection
#private_axioms HiddenDegree.GridPath.neighbor_symm
#private_axioms HiddenDegree.GridPath.within
#print axioms HiddenDegree.GridPath.unit_steps

-- HiddenDegree/GridSaturation.lean
#print axioms HiddenDegree.GridSaturation.band_length
#print axioms HiddenDegree.GridSaturation.relative_loss
#print axioms HiddenDegree.GridSaturation.cap_valid
#private_axioms HiddenDegree.GridSaturation.height_ge
#print axioms HiddenDegree.GridSaturation.saturation
#print axioms HiddenDegree.GridSaturation.distance_growth

-- HiddenDegree/GridSizeEstimates.lean
#print axioms HiddenDegree.GridSizeEstimates.bounds
#private_axioms HiddenDegree.GridSizeEstimates.split
#print axioms HiddenDegree.GridSizeEstimates.count
#print axioms HiddenDegree.GridSizeEstimates.successor
#print axioms HiddenDegree.GridSizeEstimates.log_bounds
#print axioms HiddenDegree.GridSizeEstimates.log_error
#private_axioms HiddenDegree.GridSizeEstimates.power_le_exp
#print axioms HiddenDegree.GridSizeEstimates.actual_cap_estimates

-- HiddenDegree/HiddenCharge.lean
#print axioms HiddenDegree.CollapseFamily.scaled_core
#print axioms HiddenDegree.CollapseFamily.scaled_internal
#print axioms HiddenDegree.CollapseFamily.pendant_neighbor
#print axioms HiddenDegree.CollapseFamily.pendant_forced
#print axioms HiddenDegree.CollapseFamily.inaccessible_exact
#print axioms HiddenDegree.CollapseFamily.doubled_hidden_price
#print axioms HiddenDegree.CollapseFamily.hidden_weight

-- HiddenDegree/InaccessibleCharging.lean
#private_axioms HiddenDegree.InaccessibleCharging.hole_data
#private_axioms HiddenDegree.InaccessibleCharging.mixed_absent
#private_axioms HiddenDegree.InaccessibleCharging.strict_height
#print axioms HiddenDegree.InaccessibleCharging.total_absent
#private_axioms HiddenDegree.InaccessibleCharging.choose_odd
#print axioms HiddenDegree.InaccessibleCharging.odd_absent

-- HiddenDegree/IncreasingPaths.lean
#print axioms HiddenDegree.IncreasingPaths.exists_successor
#private_axioms HiddenDegree.IncreasingPaths.terminal
#private_axioms HiddenDegree.IncreasingPaths.head_or_pred
#private_axioms HiddenDegree.IncreasingPaths.chains_of_follows
#private_axioms HiddenDegree.IncreasingPaths.lists_on_closed_set
#print axioms HiddenDegree.IncreasingPaths.increasing_path_partition

-- HiddenDegree/InterlacedDegrees.lean
#print axioms HiddenDegree.InterlacedSums.positive
#print axioms HiddenDegree.InterlacedSums.unchanged
#print axioms HiddenDegree.InterlacedSums.fresh
#print axioms HiddenDegree.InterlacedSums.realizable
#print axioms HiddenDegree.InterlacedSums.entry_reachable
#print axioms HiddenDegree.InterlacedSums.forced
#print axioms HiddenDegree.InterlacedSums.degrees

-- HiddenDegree/InterlacedEstimates.lean
#print axioms HiddenDegree.InterlacedSums.vertex_upper
#print axioms HiddenDegree.InterlacedSums.cap
#print axioms HiddenDegree.InterlacedSums.steps
#print axioms HiddenDegree.InterlacedSums.bounds
#print axioms HiddenDegree.InterlacedSums.relative_bounds

-- HiddenDegree/InterlacedFamily.lean
#print axioms HiddenDegree.InterlacedSums.extra_outside
#print axioms HiddenDegree.InterlacedSums.edges
#print axioms HiddenDegree.InterlacedSums.compulsory_vertices
#print axioms HiddenDegree.InterlacedSums.negative
#print axioms HiddenDegree.InterlacedSums.loss_order

-- HiddenDegree/InterlacedLimits.lean
#private_axioms HiddenDegree.InterlacedSums.invB
#private_axioms HiddenDegree.InterlacedSums.invQ
#private_axioms HiddenDegree.InterlacedSums.inverse
#print axioms HiddenDegree.InterlacedSums.endpoint_limit
#print axioms HiddenDegree.InterlacedSums.length_limit
#private_axioms HiddenDegree.InterlacedSums.capOverQ
#print axioms HiddenDegree.InterlacedSums.cap_limit
#private_axioms HiddenDegree.InterlacedSums.log_cap
#private_axioms HiddenDegree.InterlacedSums.last_scale
#print axioms HiddenDegree.InterlacedSums.normalized_loss

-- HiddenDegree/InterlacedPath.lean
#print axioms HiddenDegree.InterlacedSums.origin
#print axioms HiddenDegree.InterlacedSums.terminal_eq
#print axioms HiddenDegree.InterlacedSums.vertex_index
#print axioms HiddenDegree.InterlacedSums.indexed
#print axioms HiddenDegree.InterlacedSums.inject
#print axioms HiddenDegree.InterlacedSums.high_even
#private_axioms HiddenDegree.InterlacedSums.adjacent_parity
#print axioms HiddenDegree.InterlacedSums.formal
#print axioms HiddenDegree.InterlacedSums.represents
#private_axioms HiddenDegree.InterlacedSums.reach_index
#print axioms HiddenDegree.InterlacedSums.component
#print axioms HiddenDegree.InterlacedSums.path

-- HiddenDegree/InterlacedSums.lean
#print axioms HiddenDegree.InterlacedSums.radix
#print axioms HiddenDegree.InterlacedSums.pow_gap
#print axioms HiddenDegree.InterlacedSums.low_gap
#print axioms HiddenDegree.InterlacedSums.pairs
#print axioms HiddenDegree.InterlacedSums.low_bound
#print axioms HiddenDegree.InterlacedSums.gap_bands
#print axioms HiddenDegree.InterlacedSums.mixed
#print axioms HiddenDegree.InterlacedSums.high_bound

-- HiddenDegree/InterlacedVertices.lean
#print axioms HiddenDegree.InterlacedSums.unordered
#private_axioms HiddenDegree.InterlacedSums.high_pair
#print axioms HiddenDegree.InterlacedSums.pair_unique
#print axioms HiddenDegree.InterlacedSums.extra_facts
#print axioms HiddenDegree.InterlacedSums.multiple_high
#print axioms HiddenDegree.InterlacedSums.residue
#print axioms HiddenDegree.InterlacedSums.entry_excluded
#print axioms HiddenDegree.InterlacedSums.extra_excluded

-- HiddenDegree/LadderCertificateBounds.lean
#print axioms HiddenDegree.LadderCertificateBounds.crossing
#private_axioms HiddenDegree.LadderCertificateBounds.join
#print axioms HiddenDegree.LadderCertificateBounds.tour_exact
#print axioms HiddenDegree.LadderCertificateBounds.degree_upper
#print axioms HiddenDegree.LadderCertificateBounds.defect_lower
#print axioms HiddenDegree.LadderCertificateBounds.greatest

-- HiddenDegree/LadderDistance.lean
#print axioms HiddenDegree.LadderDistance.center_reached
#private_axioms HiddenDegree.LadderDistance.concat_weight
#private_axioms HiddenDegree.LadderDistance.central_walk
#private_axioms HiddenDegree.LadderDistance.graph_cost
#print axioms HiddenDegree.LadderDistance.exact_distance
#print axioms HiddenDegree.LadderDistance.defect_bounds

-- HiddenDegree/LadderEdges.lean
#print axioms HiddenDegree.LadderEdges.near_center
#print axioms HiddenDegree.LadderEdges.group_unique
#print axioms HiddenDegree.LadderEdges.two_isolated
#print axioms HiddenDegree.LadderEdges.edge_iff
#print axioms HiddenDegree.LadderEdges.same_group
#print axioms HiddenDegree.LadderEdges.central_path
#print axioms HiddenDegree.LadderEdges.outer_witness

-- HiddenDegree/LadderEntry.lean
#print axioms HiddenDegree.LadderEntry.mem_augmented
#print axioms HiddenDegree.LadderEntry.translated_augmented
#private_axioms HiddenDegree.LadderEntry.formals
#print axioms HiddenDegree.LadderEntry.translated_edge
#print axioms HiddenDegree.LadderEntry.components
#print axioms HiddenDegree.LadderEntry.internal_eq
#print axioms HiddenDegree.LadderEntry.forced_entry
#print axioms HiddenDegree.LadderEntry.grid_entry

-- HiddenDegree/LadderExactDegrees.lean
#private_axioms HiddenDegree.SmallLadderDegrees.Grid1x2.odd_ok
#private_axioms HiddenDegree.SmallLadderDegrees.Grid1x2.even_ok
#print axioms HiddenDegree.SmallLadderDegrees.Grid1x2.exact_degrees
#private_axioms HiddenDegree.SmallLadderDegrees.Grid1x3.odd_ok
#private_axioms HiddenDegree.SmallLadderDegrees.Grid1x3.even_ok
#print axioms HiddenDegree.SmallLadderDegrees.Grid1x3.exact_degrees
#private_axioms HiddenDegree.SmallLadderDegrees.Grid2x2.odd_ok
#private_axioms HiddenDegree.SmallLadderDegrees.Grid2x2.even_ok
#print axioms HiddenDegree.SmallLadderDegrees.Grid2x2.exact_degrees

-- HiddenDegree/LadderHeights.lean
#print axioms HiddenDegree.LadderHeights.mem_intended
#print axioms HiddenDegree.LadderHeights.mem_group
#print axioms HiddenDegree.LadderHeights.mem_labels
#print axioms HiddenDegree.LadderHeights.positive_center
#print axioms HiddenDegree.LadderHeights.vertex_band
#print axioms HiddenDegree.LadderHeights.label_band
#print axioms HiddenDegree.LadderHeights.divisible_vertex
#print axioms HiddenDegree.LadderHeights.divisible_label
#print axioms HiddenDegree.LadderHeights.formal
#private_axioms HiddenDegree.LadderHeights.midpoint
#print axioms HiddenDegree.LadderHeights.component
#print axioms HiddenDegree.LadderHeights.realizable

-- HiddenDegree/LadderPhases.lean
#private_axioms HiddenDegree.LadderPhases.outer_residue
#print axioms HiddenDegree.LadderPhases.odd_avoids
#private_axioms HiddenDegree.LadderPhases.first_zero
#private_axioms HiddenDegree.LadderPhases.before
#print axioms HiddenDegree.LadderPhases.separate_phases

-- HiddenDegree/LadderSixRows.lean
#private_axioms HiddenDegree.LadderSixRows.from_certificate
#print axioms HiddenDegree.LadderSixRows.grid_1_2
#print axioms HiddenDegree.LadderSixRows.grid_1_3
#print axioms HiddenDegree.LadderSixRows.grid_2_2
#print axioms HiddenDegree.LadderSixRows.grid_2_4
#print axioms HiddenDegree.LadderSixRows.grid_3_3
#print axioms HiddenDegree.LadderSixRows.grid_3_8

-- HiddenDegree/LadderTour.lean
#private_axioms HiddenDegree.LadderTour.length_join
#private_axioms HiddenDegree.LadderTour.crossing
#private_axioms HiddenDegree.LadderTour.within
#private_axioms HiddenDegree.LadderTour.crossing_length
#print axioms HiddenDegree.LadderTour.last_out
#print axioms HiddenDegree.LadderTour.last_back
#private_axioms HiddenDegree.LadderTour.label_succ
#private_axioms HiddenDegree.LadderTour.side_group
#private_axioms HiddenDegree.LadderTour.doubles
#print axioms HiddenDegree.LadderTour.outward_cover
#print axioms HiddenDegree.LadderTour.back_valid
#print axioms HiddenDegree.LadderTour.tour_length
#print axioms HiddenDegree.LadderTour.odd_upper

-- HiddenDegree/LadderTravel.lean
#private_axioms HiddenDegree.LadderTravel.level_eq
#private_axioms HiddenDegree.LadderTravel.at_group
#print axioms HiddenDegree.LadderTravel.center_potential
#private_axioms HiddenDegree.LadderTravel.adjacent_bound
#print axioms HiddenDegree.LadderTravel.step_bound
#private_axioms HiddenDegree.LadderTravel.path_bound
#print axioms HiddenDegree.LadderTravel.cost_via
#print axioms HiddenDegree.LadderTravel.even_lower
#print axioms HiddenDegree.LadderTravel.cap

-- HiddenDegree/LeafColumns.lean
#print axioms HiddenDegree.LeafColumns.leaf_iff
#print axioms HiddenDegree.LeafColumns.label_iff
#print axioms HiddenDegree.LeafColumns.vertex_iff
#print axioms HiddenDegree.LeafColumns.leaf_clique
#print axioms HiddenDegree.LeafColumns.in_column
#print axioms HiddenDegree.LeafColumns.sorted_column
#print axioms HiddenDegree.LeafColumns.four_columns
#print axioms HiddenDegree.LeafColumns.four_more
#print axioms HiddenDegree.LeafColumns.initial_values
#print axioms HiddenDegree.LeafColumns.closed_form

-- HiddenDegree/LeafExcursions.lean
#private_axioms HiddenDegree.LeafColumns.add_pair
#print axioms HiddenDegree.LeafColumns.split_suffix
#print axioms HiddenDegree.LeafColumns.length_lower

-- HiddenDegree/LocalFiberTriple.lean
#print axioms HiddenDegree.EventSides.central_partition
#private_axioms HiddenDegree.EventSides.sum_filter
#print axioms HiddenDegree.EventSides.triple_in_band
#print axioms HiddenDegree.EventSides.local_fiber_triple

-- HiddenDegree/MaskBlocksPacked.lean
#print axioms HiddenDegree.BitFamilies.Blocks.join_parts
#print axioms HiddenDegree.BitFamilies.Blocks.lo_join
#print axioms HiddenDegree.BitFamilies.Blocks.hi_join
#print axioms HiddenDegree.BitFamilies.Blocks.parts_eq
#private_axioms HiddenDegree.BitFamilies.Blocks.parts_or
#print axioms HiddenDegree.BitFamilies.Blocks.low_mark
#print axioms HiddenDegree.BitFamilies.Blocks.high_mark
#private_axioms HiddenDegree.BitFamilies.Blocks.predecessors
#print axioms HiddenDegree.BitFamilies.Blocks.mark_iff

-- HiddenDegree/MaskClosure.lean
#print axioms HiddenDegree.Enumeration.next_mask_mono
#print axioms HiddenDegree.Enumeration.follow_mask_mono
#print axioms HiddenDegree.Enumeration.follow_append
#print axioms HiddenDegree.Enumeration.legal_append
#print axioms HiddenDegree.Enumeration.constant_mask_prefix
#private_axioms HiddenDegree.Enumeration.prepend_same
#print axioms HiddenDegree.Enumeration.maskBlocks_iff
#print axioms HiddenDegree.Enumeration.terminal_cost_order
#print axioms HiddenDegree.Enumeration.maskBlocks_eq_prefix_recurrence

-- HiddenDegree/MaskEntry.lean
#print axioms HiddenDegree.Enumeration.even_seed_eq
#print axioms HiddenDegree.Enumeration.even_separate_entries
#print axioms HiddenDegree.Enumeration.suffix_dominance

-- HiddenDegree/MaskShortestPaths.lean
#print axioms HiddenDegree.Enumeration.MaskShortestPaths.follow_mark
#print axioms HiddenDegree.Enumeration.MaskShortestPaths.same_terminal
#private_axioms HiddenDegree.Enumeration.MaskShortestPaths.choose_min
#private_axioms HiddenDegree.Enumeration.MaskShortestPaths.extend
#print axioms HiddenDegree.Enumeration.MaskShortestPaths.split_last
#private_axioms HiddenDegree.Enumeration.MaskShortestPaths.reached
#print axioms HiddenDegree.Enumeration.MaskShortestPaths.close_iff
#print axioms HiddenDegree.Enumeration.MaskShortestPaths.table_iff
#print axioms HiddenDegree.Enumeration.MaskShortestPaths.terminal_iff

-- HiddenDegree/MatchingContinuousProfiles.lean
#print axioms HiddenDegree.ContinuousBranches.profile_beyond

-- HiddenDegree/MidpointGraphs.lean
#print axioms HiddenDegree.MidpointGraphs.independent_progression_free
#print axioms HiddenDegree.MidpointGraphs.indepNum_le_roth
#print axioms HiddenDegree.MidpointGraphs.induced_path_vertices
#print axioms HiddenDegree.MidpointGraphs.shortest_is_induced
#print axioms HiddenDegree.MidpointGraphs.pathWeight_le
#print axioms HiddenDegree.MidpointGraphs.exists_short_path
#print axioms HiddenDegree.MidpointGraphs.mem_vertices
#print axioms HiddenDegree.MidpointGraphs.reachable_midpoint_closed
#print axioms HiddenDegree.MidpointGraphs.reachable_connected

-- HiddenDegree/MissingDegrees.lean
#print axioms HiddenDegree.Enumeration.Projected.empty_class
#private_axioms HiddenDegree.Enumeration.Projected.eq_mask
#private_axioms HiddenDegree.Enumeration.Projected.at_budget
#private_axioms HiddenDegree.Enumeration.Projected.terminal
#private_axioms HiddenDegree.Enumeration.Projected.from_mask
#private_axioms HiddenDegree.Enumeration.Projected.selected_support
#print axioms HiddenDegree.Enumeration.Projected.selection_card
#print axioms HiddenDegree.Enumeration.Projected.selection_maximum
#private_axioms HiddenDegree.Enumeration.Projected.select_spec
#print axioms HiddenDegree.Enumeration.Projected.packed_selection
#print axioms HiddenDegree.Enumeration.Projected.projected_selection

-- HiddenDegree/MissingOne.lean
#print axioms HiddenDegree.Enumeration.Projected.missing_even
#private_axioms HiddenDegree.Enumeration.Projected.selected
#private_axioms HiddenDegree.Enumeration.Projected.bits_missing
#private_axioms HiddenDegree.Enumeration.Projected.mask_spec
#print axioms HiddenDegree.Enumeration.Projected.missing_count

-- HiddenDegree/MissingOne20.lean
#print axioms HiddenDegree.Enumeration.Projected.missing_one_20

-- HiddenDegree/MissingOne26.lean
#print axioms HiddenDegree.Enumeration.Projected.missing_one_26

-- HiddenDegree/NegativeDefect.lean
#private_axioms HiddenDegree.NegativeDefect.pointwise
#print axioms HiddenDegree.NegativeDefect.attained
#print axioms HiddenDegree.NegativeDefect.upper
#print axioms HiddenDegree.NegativeDefect.family_maximum
#private_axioms HiddenDegree.NegativeDefect.family_entry_set
#private_axioms HiddenDegree.NegativeDefect.family_entry_cap
#private_axioms HiddenDegree.NegativeDefect.degree_congr
#print axioms HiddenDegree.NegativeDefect.lower
#private_axioms HiddenDegree.NegativeDefect.rates
#print axioms HiddenDegree.NegativeDefect.maximum_order
#print axioms HiddenDegree.NegativeDefect.cap_tends_to_infinity
#print axioms HiddenDegree.NegativeDefect.collapse_orders

-- HiddenDegree/NineCriticalValues.lean
#private_axioms HiddenDegree.NineCriticalValues.evaluate
#print axioms HiddenDegree.NineCriticalValues.degree_nine

-- HiddenDegree/NonturningPersistence.lean
#print axioms HiddenDegree.EventSides.continuous_nonturn
#print axioms HiddenDegree.EventSides.unique_near_nonturn

-- HiddenDegree/OddLeafDegree.lean
#private_axioms HiddenDegree.LeafColumns.returns
#private_axioms HiddenDegree.LeafColumns.travel
#private_axioms HiddenDegree.LeafColumns.visit
#private_axioms HiddenDegree.LeafColumns.valid_clique
#private_axioms HiddenDegree.LeafColumns.support
#print axioms HiddenDegree.LeafColumns.feasible
#print axioms HiddenDegree.LeafColumns.degree_eq_candidate
#print axioms HiddenDegree.LeafColumns.recurrence
#print axioms HiddenDegree.LeafColumns.base_degrees
#print axioms HiddenDegree.LeafColumns.formula

-- HiddenDegree/OnePoleCoefficient.lean
#print axioms HiddenDegree.LeafColumns.spectrum_greatest
#print axioms HiddenDegree.LeafColumns.one_pole_bounds
#print axioms HiddenDegree.LeafColumns.degree_at_cap
#print axioms HiddenDegree.LeafColumns.one_pole_eventual_lower

-- HiddenDegree/OpenCoverTravel.lean
#print axioms HiddenDegree.OpenCoverTravel.traversal

-- HiddenDegree/OrderedRealization.lean
#print axioms HiddenDegree.WalkRealization.positive_leading_of_final_descent
#private_axioms HiddenDegree.WalkRealization.adjacent_values
#private_axioms HiddenDegree.WalkRealization.oriented_davis
#print axioms HiddenDegree.WalkRealization.realize_alternating_list

-- HiddenDegree/PackedPopcount.lean
#private_axioms HiddenDegree.Enumeration.Projected.sum_bits
#print axioms HiddenDegree.Enumeration.Projected.pop_correct
#print axioms HiddenDegree.Enumeration.Projected.count_from_certificate

-- HiddenDegree/PackedTransitions.lean
#print axioms HiddenDegree.Enumeration.Packed.merge_bit
#print axioms HiddenDegree.Enumeration.Packed.step_bit
#print axioms HiddenDegree.Enumeration.Packed.incoming_iff
#print axioms HiddenDegree.Enumeration.Packed.checkRows_sound

-- HiddenDegree/Pairing.lean
#print axioms HiddenDegree.Pairing.covers
#print axioms HiddenDegree.Pairing.sorted_charges
#private_axioms HiddenDegree.Pairing.count_cons
#private_axioms HiddenDegree.Pairing.group_capacity
#print axioms HiddenDegree.Pairing.threshold_lower
#print axioms HiddenDegree.Pairing.threshold_attained
#private_axioms HiddenDegree.Pairing.sum_counts
#print axioms HiddenDegree.Pairing.optimal

-- HiddenDegree/ParallelCount.lean
#private_axioms HiddenDegree.Enumeration.Projected.ParallelCount.mask_repeat
#private_axioms HiddenDegree.Enumeration.Projected.ParallelCount.mask_size
#private_axioms HiddenDegree.Enumeration.Projected.ParallelCount.no_carry
#private_axioms HiddenDegree.Enumeration.Projected.ParallelCount.masked_halves
#private_axioms HiddenDegree.Enumeration.Projected.ParallelCount.step_split
#private_axioms HiddenDegree.Enumeration.Projected.ParallelCount.sweep_lt
#private_axioms HiddenDegree.Enumeration.Projected.ParallelCount.sweep_split
#print axioms HiddenDegree.Enumeration.Projected.ParallelCount.sweep_eq_pop
#print axioms HiddenDegree.Enumeration.Projected.ParallelCount.checked_count

-- HiddenDegree/ParallelCut10.lean
#print axioms HiddenDegree.CutParallelCoverage.universal_10

-- HiddenDegree/ParallelCut10Group0.lean
#private_axioms HiddenDegree.CutParallelCoverage.chunk_10_0
#print axioms HiddenDegree.CutParallelCoverage.group_10_0

-- HiddenDegree/ParentEdgeBudget.lean
#private_axioms HiddenDegree.ParentEdgeBudget.closer
#print axioms HiddenDegree.ParentEdgeBudget.spanning

-- HiddenDegree/Parity.lean
#print axioms HiddenDegree.Walk.endpoint_succ
#print axioms HiddenDegree.Walk.length_succ
#print axioms HiddenDegree.Walk.emissions_succ
#print axioms HiddenDegree.Walk.lift_length
#print axioms HiddenDegree.Walk.lift_emissions
#print axioms HiddenDegree.Walk.lift_admissible
#print axioms HiddenDegree.Walk.positive_tail
#print axioms HiddenDegree.Walk.every_even_emitting_one_is_lift
#print axioms HiddenDegree.Walk.odd_emissions_pos
#print axioms HiddenDegree.Walk.parity_lift

-- HiddenDegree/ParityExtrema.lean
#private_axioms HiddenDegree.ParityExtrema.lift_eq
#print axioms HiddenDegree.ParityExtrema.degree_lift
#print axioms HiddenDegree.ParityExtrema.lift_characterization
#print axioms HiddenDegree.ParityExtrema.odd_cap
#private_axioms HiddenDegree.ParityExtrema.mem_class
#private_axioms HiddenDegree.ParityExtrema.le_class
#private_axioms HiddenDegree.ParityExtrema.le_D
#print axioms HiddenDegree.ParityExtrema.even_cap_identity
#print axioms HiddenDegree.ParityExtrema.degree_monotone
#print axioms HiddenDegree.ParityExtrema.successive_error

-- HiddenDegree/ParityFailure.lean
#print axioms HiddenDegree.Enumeration.parity_before_failure
#print axioms HiddenDegree.Enumeration.failure_at_thirteen
#print axioms HiddenDegree.Enumeration.even_extremizer
#print axioms HiddenDegree.Enumeration.first_failure

-- HiddenDegree/ParityWitness.lean
#print axioms HiddenDegree.Enumeration.counterexample_from_cap25

-- HiddenDegree/PathCoverDegrees.lean
#private_axioms HiddenDegree.PathCoverTravel.potential_at
#private_axioms HiddenDegree.PathCoverTravel.step
#private_axioms HiddenDegree.PathCoverTravel.visit
#print axioms HiddenDegree.PathCoverTravel.odd_exact
#print axioms HiddenDegree.PathCoverTravel.open_exact

-- HiddenDegree/PathCoverTravel.lean
#print axioms HiddenDegree.PathCoverTravel.last_out
#print axioms HiddenDegree.PathCoverTravel.last_back
#print axioms HiddenDegree.PathCoverTravel.adds
#print axioms HiddenDegree.PathCoverTravel.mem_labels
#print axioms HiddenDegree.PathCoverTravel.back_emits
#print axioms HiddenDegree.PathCoverTravel.travel
#print axioms HiddenDegree.PathCoverTravel.real
#print axioms HiddenDegree.PathCoverTravel.variation

-- HiddenDegree/PoleCrossings.lean
#print axioms HiddenDegree.TwoPoleDegree.odd_representation
#print axioms HiddenDegree.TwoPoleDegree.optional_leaf_edge
#print axioms HiddenDegree.TwoPoleDegree.optional_pole_edge
#print axioms HiddenDegree.TwoPoleDegree.cut_characterization
#print axioms HiddenDegree.TwoPoleDegree.cut_count
#print axioms HiddenDegree.TwoPoleDegree.compulsory_weight
#print axioms HiddenDegree.TwoPoleDegree.forced_spokes

-- HiddenDegree/PoleResidue.lean
#print axioms HiddenDegree.TwoPoleDegree.in_spokes
#print axioms HiddenDegree.TwoPoleDegree.distinct_spokes
#print axioms HiddenDegree.TwoPoleDegree.every_spoke
#print axioms HiddenDegree.TwoPoleDegree.spokes_cost
#print axioms HiddenDegree.TwoPoleDegree.spokes_parity
#print axioms HiddenDegree.TwoPoleDegree.residual_path

-- HiddenDegree/PoleTours.lean
#print axioms HiddenDegree.TwoPoleDegree.zig_end
#print axioms HiddenDegree.TwoPoleDegree.zig_edges
#private_axioms HiddenDegree.TwoPoleDegree.zig_profile
#print axioms HiddenDegree.TwoPoleDegree.zig_support
#print axioms HiddenDegree.TwoPoleDegree.euler_even
#private_axioms HiddenDegree.TwoPoleDegree.concat
#print axioms HiddenDegree.TwoPoleDegree.double_spoke

-- HiddenDegree/PolynomialBounds.lean
#print axioms HiddenDegree.PolynomialBounds.actual_normalized_odd
#print axioms HiddenDegree.PolynomialBounds.odd_polynomial_walk
#print axioms HiddenDegree.PolynomialBounds.compulsory_minimumDegree
#print axioms HiddenDegree.PolynomialBounds.count_five_original_degree_lower
#print axioms HiddenDegree.PolynomialBounds.degree_lower_odd_witness
#print axioms HiddenDegree.PolynomialBounds.degree_lower_even_witness

-- HiddenDegree/PolynomialConsequences.lean
#private_axioms HiddenDegree.PolynomialConsequences.actual_support
#print axioms HiddenDegree.PolynomialConsequences.odd_spectrum_realizable
#print axioms HiddenDegree.PolynomialConsequences.root_component_realizability
#print axioms HiddenDegree.PolynomialConsequences.odd_minimum_degree
#print axioms HiddenDegree.PolynomialConsequences.enlarged_is_insert
#print axioms HiddenDegree.PolynomialConsequences.five_is_new
#print axioms HiddenDegree.PolynomialConsequences.original_real
#print axioms HiddenDegree.PolynomialConsequences.inserted_real
#print axioms HiddenDegree.PolynomialConsequences.original_degree
#private_axioms HiddenDegree.PolynomialConsequences.degree_congr
#private_axioms HiddenDegree.PolynomialConsequences.inserted_cost
#print axioms HiddenDegree.PolynomialConsequences.inserted_degree_bounds
#print axioms HiddenDegree.PolynomialConsequences.relative_degree_collapse
#private_axioms HiddenDegree.PolynomialConsequences.ratio_lt
#print axioms HiddenDegree.PolynomialConsequences.degreeRatio_tendsto_zero
#private_axioms HiddenDegree.PolynomialConsequences.polynomial_from_support
#print axioms HiddenDegree.PolynomialConsequences.polynomial_parity_lift
#print axioms HiddenDegree.PolynomialConsequences.fixed_witness_degrees
#print axioms HiddenDegree.PolynomialConsequences.witness_cap_lower_bounds
#print axioms HiddenDegree.PolynomialConsequences.entry_degree_bounds
#print axioms HiddenDegree.PolynomialConsequences.negative_entry_defect
#print axioms HiddenDegree.PolynomialConsequences.figure_two_polynomial_rows

-- HiddenDegree/PolynomialExamples.lean
#print axioms HiddenDegree.PolynomialFibers.square_fiber_neg_one
#print axioms HiddenDegree.PolynomialFibers.square_fiber_zero
#print axioms HiddenDegree.PolynomialFibers.square_fiber_one
#print axioms HiddenDegree.PolynomialFibers.square_spectrum
#print axioms HiddenDegree.PolynomialFibers.minimumDegree_quadratic_spectrum

-- HiddenDegree/PolynomialFibers.lean
#print axioms HiddenDegree.PolynomialFibers.mem_fiber
#print axioms HiddenDegree.PolynomialFibers.fiber_as_set
#print axioms HiddenDegree.PolynomialFibers.fiber_finite
#print axioms HiddenDegree.PolynomialFibers.fiberCount_eq_ncard
#print axioms HiddenDegree.PolynomialFibers.fiberCount_le_degree
#print axioms HiddenDegree.PolynomialFibers.mem_spectrum
#print axioms HiddenDegree.PolynomialFibers.spectrum_as_range
#print axioms HiddenDegree.PolynomialFibers.spectrum_nonempty
#private_axioms HiddenDegree.PolynomialFibers.exists_degree
#print axioms HiddenDegree.PolynomialFibers.minimumDegree_attained
#print axioms HiddenDegree.PolynomialFibers.minimumDegree_le
#print axioms HiddenDegree.PolynomialFibers.label_le_minimumDegree
#print axioms HiddenDegree.PolynomialFibers.mem_cappedSpectra
#print axioms HiddenDegree.PolynomialFibers.minimumDegree_le_extremalDegree
#print axioms HiddenDegree.PolynomialFibers.extremalDegree_le
#print axioms HiddenDegree.PolynomialFibers.identity_fiber
#print axioms HiddenDegree.PolynomialFibers.identity_spectrum
#print axioms HiddenDegree.PolynomialFibers.minimumDegree_singleton_one
#print axioms HiddenDegree.PolynomialFibers.extremalDegree_attained

-- HiddenDegree/PolynomialMidpoint.lean
#private_axioms HiddenDegree.CriticalLevels.branch_balance
#private_axioms HiddenDegree.CriticalLevels.mem_interiorCritical
#print axioms HiddenDegree.CriticalLevels.induction_on_branches
#print axioms HiddenDegree.CriticalLevels.open_midpoint
#print axioms HiddenDegree.CriticalLevels.enclosing_interval
#print axioms HiddenDegree.CriticalLevels.polynomial_midpoint
#private_axioms HiddenDegree.CriticalLevels.separates
#print axioms HiddenDegree.CriticalLevels.isolated_critical_values
#print axioms HiddenDegree.CriticalLevels.local_polynomial_midpoint
#print axioms HiddenDegree.CriticalLevels.maximum_on_regular_interval
#print axioms HiddenDegree.CriticalLevels.regular_interval_constant

-- HiddenDegree/PolynomialOrientation.lean
#print axioms HiddenDegree.PolynomialFibers.fiber_negateOutput
#print axioms HiddenDegree.PolynomialFibers.spectrum_negateOutput
#print axioms HiddenDegree.PolynomialFibers.zero_absent_iff_odd_degree
#print axioms HiddenDegree.PolynomialFibers.two_preimages_of_upward_tails
#print axioms HiddenDegree.PolynomialFibers.even_upward_fiber_lower

-- HiddenDegree/PolynomialParity.lean
#print axioms HiddenDegree.PolynomialFibers.zero_mem_spectrum_iff_not_surjective
#private_axioms HiddenDegree.PolynomialFibers.reflected_degree_pos
#private_axioms HiddenDegree.PolynomialFibers.left_limit_of_reflected_right
#print axioms HiddenDegree.PolynomialFibers.surjective_of_odd_degree
#print axioms HiddenDegree.PolynomialFibers.has_extremum_of_even_degree
#print axioms HiddenDegree.PolynomialFibers.not_surjective_of_even_degree
#print axioms HiddenDegree.PolynomialFibers.zero_mem_spectrum_iff_even_degree
#print axioms HiddenDegree.PolynomialFibers.zero_mem_iff_even_minimumDegree
#print axioms HiddenDegree.PolynomialFibers.tails_of_nonnegative_leadingCoeff

-- HiddenDegree/PolynomialSweep.lean
#private_axioms HiddenDegree.PolynomialSweep.regular_before
#private_axioms HiddenDegree.PolynomialSweep.regular_after
#private_axioms HiddenDegree.PolynomialSweep.sweep_band
#print axioms HiddenDegree.PolynomialSweep.polynomial_to_walk
#print axioms HiddenDegree.PolynomialSweep.minimumDegree_walk

-- HiddenDegree/PolynomialTails.lean
#print axioms HiddenDegree.CriticalLevels.bounded_critical_points
#private_axioms HiddenDegree.CriticalLevels.eventually_beyond
#print axioms HiddenDegree.CriticalLevels.upper_tail_count
#private_axioms HiddenDegree.CriticalLevels.neg_limit
#print axioms HiddenDegree.CriticalLevels.lower_tail_count
#print axioms HiddenDegree.CriticalLevels.positive_leading_tail_counts
#print axioms HiddenDegree.CriticalLevels.normalized_tail_counts

-- HiddenDegree/PositiveDefect.lean
#print axioms HiddenDegree.PositiveDefect.distance_upper
#print axioms HiddenDegree.PositiveDefect.radius_upper
#print axioms HiddenDegree.PositiveDefect.pointwise
#print axioms HiddenDegree.PositiveDefect.attained
#print axioms HiddenDegree.PositiveDefect.monotone
#print axioms HiddenDegree.PositiveDefect.upper
#print axioms HiddenDegree.PositiveDefect.subquadratic
#print axioms HiddenDegree.PositiveDefect.transfer

-- HiddenDegree/PrimitiveCertificateRows.lean
#print axioms HiddenDegree.PrimitiveCertificateTree.checked_range
#print axioms HiddenDegree.PrimitiveCertificateTree.supplementary_tree
#print axioms HiddenDegree.PrimitiveCertificateTree.supplementary_degrees

-- HiddenDegree/PrimitiveCertificateTree.lean
#private_axioms HiddenDegree.PrimitiveCertificateTree.connected
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_of_check
#print axioms HiddenDegree.PrimitiveCertificateTree.representation
#print axioms HiddenDegree.PrimitiveCertificateTree.inserted_degree
#print axioms HiddenDegree.PrimitiveCertificateTree.entry_comparison

-- HiddenDegree/PrimitiveChecks11.lean
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_11
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_11

-- HiddenDegree/PrimitiveChecksMedium.lean
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_6
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_6
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_7
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_7
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_8
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_8
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_9
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_9
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_10
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_10

-- HiddenDegree/PrimitiveChecksSmall.lean
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_1
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_1
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_2
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_2
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_3
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_3
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_4
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_4
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_5
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_5

-- HiddenDegree/PrimitiveLanes.lean
#private_axioms HiddenDegree.PrimitiveCertificateTree.chain_snoc
#private_axioms HiddenDegree.PrimitiveCertificateTree.arcs_snoc
#private_axioms HiddenDegree.PrimitiveCertificateTree.points_next
#private_axioms HiddenDegree.PrimitiveCertificateTree.points_last
#print axioms HiddenDegree.PrimitiveCertificateTree.lane_iff
#print axioms HiddenDegree.PrimitiveCertificateTree.old_lanes
#print axioms HiddenDegree.PrimitiveCertificateTree.new_lanes

-- HiddenDegree/PrimitiveSparseTour.lean
#print axioms HiddenDegree.PrimitiveCertificateTree.checks_of_sparse
#print axioms HiddenDegree.PrimitiveCertificateTree.children_eq
#print axioms HiddenDegree.PrimitiveCertificateTree.sparseRoute_eq
#private_axioms HiddenDegree.PrimitiveCertificateTree.bit
#print axioms HiddenDegree.PrimitiveCertificateTree.tour_of_sparse

-- HiddenDegree/PrimitiveTreeCheck.lean
#print axioms HiddenDegree.PrimitiveCertificateTree.edge_count
#print axioms HiddenDegree.PrimitiveCertificateTree.checks_of_list

-- HiddenDegree/PrimitiveTreeFamily.lean
#print axioms HiddenDegree.PrimitiveCertificateTree.vertex_iff
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_edge_iff
#print axioms HiddenDegree.PrimitiveCertificateTree.parent_valid
#print axioms HiddenDegree.PrimitiveCertificateTree.vertex_set
#private_axioms HiddenDegree.PrimitiveCertificateTree.branch_injective
#private_axioms HiddenDegree.PrimitiveCertificateTree.branches
#print axioms HiddenDegree.PrimitiveCertificateTree.emission_set
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_weight
#print axioms HiddenDegree.PrimitiveCertificateTree.tree_checks
#print axioms HiddenDegree.PrimitiveCertificateTree.spanning_tree

-- HiddenDegree/ProgressionFreeEntryTree.lean
#print axioms HiddenDegree.SubtreeMinimum.doubled_forces_vertex
#print axioms HiddenDegree.SubtreeMinimum.same_weight
#private_axioms HiddenDegree.SubtreeMinimum.displacement
#print axioms HiddenDegree.SubtreeMinimum.nonpositive

-- HiddenDegree/ProgressionFreeStars.lean
#print axioms HiddenDegree.ProgressionFreeStars.mem_labels
#print axioms HiddenDegree.ProgressionFreeStars.star_vertices
#private_axioms HiddenDegree.ProgressionFreeStars.spoke
#print axioms HiddenDegree.ProgressionFreeStars.star_adj
#print axioms HiddenDegree.ProgressionFreeStars.private_spoke
#private_axioms HiddenDegree.ProgressionFreeStars.tour_returns
#private_axioms HiddenDegree.ProgressionFreeStars.tour_cost
#private_axioms HiddenDegree.ProgressionFreeStars.tour_support
#print axioms HiddenDegree.ProgressionFreeStars.realizable
#print axioms HiddenDegree.ProgressionFreeStars.star_witness_sum
#private_axioms HiddenDegree.ProgressionFreeStars.entry_of_visit
#private_axioms HiddenDegree.ProgressionFreeStars.length_entries
#print axioms HiddenDegree.ProgressionFreeStars.star_minimum
#print axioms HiddenDegree.ProgressionFreeStars.star_tree_weight

-- HiddenDegree/ProjectedCaps.lean
#print axioms HiddenDegree.Enumeration.Projected.enlarge
#print axioms HiddenDegree.Enumeration.Projected.address_bound
#print axioms HiddenDegree.Enumeration.Projected.legal_mask_bound
#print axioms HiddenDegree.Enumeration.Projected.trim_bit
#print axioms HiddenDegree.Enumeration.Projected.smaller_upper
#print axioms HiddenDegree.Enumeration.Projected.smaller_lower

-- HiddenDegree/ProjectedCertificate.lean
#print axioms HiddenDegree.Enumeration.Projected.closed_sound
#print axioms HiddenDegree.Enumeration.Projected.upper_sound
#print axioms HiddenDegree.Enumeration.Projected.checked_lower
#print axioms HiddenDegree.Enumeration.Projected.restrict_cap

-- HiddenDegree/ProjectedRecurrence.lean
#print axioms HiddenDegree.Enumeration.Projected.seed
#print axioms HiddenDegree.Enumeration.Projected.can_step
#print axioms HiddenDegree.Enumeration.Projected.table_exact
#print axioms HiddenDegree.Enumeration.Projected.insert_iff
#print axioms HiddenDegree.Enumeration.Projected.fits
#print axioms HiddenDegree.Enumeration.Projected.combine_iff
#print axioms HiddenDegree.Enumeration.Projected.check_sound

-- HiddenDegree/QuadraticNecessity.lean
#print axioms HiddenDegree.ExtremalCoefficients.witness_with_holes
#print axioms HiddenDegree.ExtremalCoefficients.excess_forces_charge
#print axioms HiddenDegree.ExtremalCoefficients.positive_quadratic_tent

-- HiddenDegree/ReachableCoefficient.lean
#print axioms HiddenDegree.ReachableCoefficient.restricted_le_global
#print axioms HiddenDegree.ReachableCoefficient.restricted_upper
#print axioms HiddenDegree.ReachableCoefficient.two_pole_lower
#private_axioms HiddenDegree.ReachableCoefficient.lower_comparison
#print axioms HiddenDegree.ReachableCoefficient.restricted_limit
#print axioms HiddenDegree.ReachableCoefficient.global_eventual_lower

-- HiddenDegree/ReachableHeights.lean
#print axioms HiddenDegree.Walk.endpoints_at_maximum
#print axioms HiddenDegree.Walk.example_component
#print axioms HiddenDegree.Walk.example_inaccessible
#print axioms HiddenDegree.Walk.example_six_representation
#print axioms HiddenDegree.Walk.example_realizable

-- HiddenDegree/ReachableStability.lean
#private_axioms HiddenDegree.ReachableStability.zero_iff
#print axioms HiddenDegree.ReachableStability.loss_iff
#private_axioms HiddenDegree.ReachableStability.degree_interval
#print axioms HiddenDegree.ReachableStability.stability

-- HiddenDegree/ReebFibers.lean
#print axioms HiddenDegree.ReebFibers.fiber_discrete
#print axioms HiddenDegree.ReebFibers.fiber_component
#print axioms HiddenDegree.ReebFibers.same_component_iff

-- HiddenDegree/ResidualEdges.lean
#print axioms HiddenDegree.Residual.cons_cost
#print axioms HiddenDegree.Residual.add_cost
#print axioms HiddenDegree.Residual.edges_cost
#print axioms HiddenDegree.Residual.edges_boundary
#print axioms HiddenDegree.Residual.no_loop
#print axioms HiddenDegree.Residual.edge_of_step
#print axioms HiddenDegree.Residual.path_cost
#print axioms HiddenDegree.Residual.path_in_residue

-- HiddenDegree/RootedPaths.lean
#private_axioms HiddenDegree.RootedPaths.length_le
#print axioms HiddenDegree.RootedPaths.le_longest
#print axioms HiddenDegree.RootedPaths.attained
#print axioms HiddenDegree.RootedPaths.positive
#print axioms HiddenDegree.RootedPaths.upper

-- HiddenDegree/RootedPrefix0.lean
#private_axioms HiddenDegree.RootedPrefixCensus.block_0_0_ok
#print axioms HiddenDegree.RootedPrefixCensus.level_0_ok
#print axioms HiddenDegree.RootedPrefixCensus.rows_0
#print axioms HiddenDegree.RootedPrefixCensus.card_0

-- HiddenDegree/RootedPrefix1.lean
#private_axioms HiddenDegree.RootedPrefixCensus.block_1_0_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_1_4_ok
#print axioms HiddenDegree.RootedPrefixCensus.level_1_ok
#print axioms HiddenDegree.RootedPrefixCensus.rows_1
#print axioms HiddenDegree.RootedPrefixCensus.card_1

-- HiddenDegree/RootedPrefix2.lean
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_0_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_4_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_8_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_12_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_16_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_20_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_24_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_28_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_32_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_2_36_ok
#print axioms HiddenDegree.RootedPrefixCensus.level_2_ok
#print axioms HiddenDegree.RootedPrefixCensus.rows_2
#print axioms HiddenDegree.RootedPrefixCensus.card_2

-- HiddenDegree/RootedPrefix3.lean
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_0_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_4_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_8_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_12_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_16_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_20_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_24_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_28_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_32_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_36_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_40_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_44_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_48_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_52_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_56_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_60_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_64_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_68_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_72_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_76_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_80_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_84_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_88_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_92_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_96_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_100_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_104_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_108_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_112_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_116_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_3_120_ok
#print axioms HiddenDegree.RootedPrefixCensus.level_3_ok
#print axioms HiddenDegree.RootedPrefixCensus.rows_3
#print axioms HiddenDegree.RootedPrefixCensus.card_3

-- HiddenDegree/RootedPrefix4.lean
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_0_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_4_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_8_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_12_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_16_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_20_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_24_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_28_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_32_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_36_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_40_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_44_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_48_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_52_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_56_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_60_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_64_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_68_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_72_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_76_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_4_80_ok
#print axioms HiddenDegree.RootedPrefixCensus.level_4_ok
#print axioms HiddenDegree.RootedPrefixCensus.rows_4
#print axioms HiddenDegree.RootedPrefixCensus.card_4

-- HiddenDegree/RootedPrefix5.lean
#private_axioms HiddenDegree.RootedPrefixCensus.block_5_0_ok
#private_axioms HiddenDegree.RootedPrefixCensus.block_5_4_ok
#print axioms HiddenDegree.RootedPrefixCensus.level_5_ok
#print axioms HiddenDegree.RootedPrefixCensus.rows_5
#print axioms HiddenDegree.RootedPrefixCensus.card_5

-- HiddenDegree/RootedPrefix6.lean
#print axioms HiddenDegree.RootedPrefixCensus.level_6_ok
#print axioms HiddenDegree.RootedPrefixCensus.rows_6
#print axioms HiddenDegree.RootedPrefixCensus.card_6

-- HiddenDegree/RootedPrefix7.lean
#print axioms HiddenDegree.RootedPrefixCensus.level_7_ok
#print axioms HiddenDegree.RootedPrefixCensus.rows_7
#print axioms HiddenDegree.RootedPrefixCensus.card_7
#print axioms HiddenDegree.RootedPrefixCensus.census
#print axioms HiddenDegree.RootedPrefixCensus.total

-- HiddenDegree/RootedPrefixCensus.lean
#private_axioms HiddenDegree.RootedPrefixCensus.entry_word
#private_axioms HiddenDegree.RootedPrefixCensus.accepted
#print axioms HiddenDegree.RootedPrefixCensus.complete
#private_axioms HiddenDegree.RootedPrefixCensus.size
#print axioms HiddenDegree.RootedPrefixCensus.sound
#print axioms HiddenDegree.RootedPrefixCensus.empty_above
#print axioms HiddenDegree.RootedPrefixCensus.repeated_sum
#print axioms HiddenDegree.RootedPrefixCensus.transfer

-- HiddenDegree/RootedPrefixStep.lean
#print axioms HiddenDegree.RootedPrefixCensus.finite_step

-- HiddenDegree/RootedTransfer.lean
#print axioms HiddenDegree.RootedTransfer.excess
#print axioms HiddenDegree.RootedTransfer.lower
#print axioms HiddenDegree.RootedTransfer.transfer

-- HiddenDegree/RoutingExtrema.lean
#print axioms HiddenDegree.Routing.candidates_exact
#print axioms HiddenDegree.Routing.candidates_injective
#private_axioms HiddenDegree.Routing.error_le_twice_tree
#print axioms HiddenDegree.Routing.extrema_upper
#print axioms HiddenDegree.Routing.roth_interval_cover
#print axioms HiddenDegree.Routing.roth_number_consecutive
#print axioms HiddenDegree.Routing.roth_interval_subdivision
#print axioms HiddenDegree.Routing.star_cap
#print axioms HiddenDegree.Routing.progression_free_stars_lower
#print axioms HiddenDegree.Routing.extrema_lower
#print axioms HiddenDegree.Routing.sharp_order

-- HiddenDegree/RoutingUpper.lean
#print axioms HiddenDegree.Routing.end_heights
#print axioms HiddenDegree.Routing.lengths
#print axioms HiddenDegree.Routing.emissions_iff
#private_axioms HiddenDegree.Routing.package_witnesses
#print axioms HiddenDegree.Routing.covering_tour
#print axioms HiddenDegree.Routing.compulsory_degree_bounds
#print axioms HiddenDegree.Routing.uniform_routing_error

-- HiddenDegree/RowBlocks.lean
#print axioms HiddenDegree.Enumeration.Projected.join26

-- HiddenDegree/RowCertificate.lean
#print axioms HiddenDegree.Enumeration.Projected.first_row
#print axioms HiddenDegree.Enumeration.Projected.add_row
#print axioms HiddenDegree.Enumeration.Projected.assemble
#print axioms HiddenDegree.Enumeration.Projected.lower_by_difference

-- HiddenDegree/SectionFive.lean
#print axioms HiddenDegree.Enumeration.first_exception
#print axioms HiddenDegree.Enumeration.simultaneous_extremizers
#print axioms HiddenDegree.Enumeration.degree_table
#print axioms HiddenDegree.Enumeration.exact_even_partition

-- HiddenDegree/Sensitivity.lean
#private_axioms HiddenDegree.Sensitivity.bill_sum
#print axioms HiddenDegree.Sensitivity.error_bounds
#print axioms HiddenDegree.Sensitivity.sensitivity
#private_axioms HiddenDegree.Sensitivity.cost_mono
#print axioms HiddenDegree.Sensitivity.capped_cost
#private_axioms HiddenDegree.Sensitivity.charge
#print axioms HiddenDegree.Sensitivity.growth
#private_axioms HiddenDegree.Sensitivity.reverse_reaches
#print axioms HiddenDegree.Sensitivity.component_iff
#print axioms HiddenDegree.Sensitivity.component_inaccessible
#print axioms HiddenDegree.Sensitivity.component_drop
#private_axioms HiddenDegree.Sensitivity.count_mem
#private_axioms HiddenDegree.Sensitivity.norm_real
#private_axioms HiddenDegree.Sensitivity.degree_eq_of_spectrum
#print axioms HiddenDegree.Sensitivity.added_counts

-- HiddenDegree/ShortestCutPairs.lean
#print axioms HiddenDegree.ShortestCutPairs.compulsory
#print axioms HiddenDegree.ShortestCutPairs.crossing_le
#print axioms HiddenDegree.ShortestCutPairs.price_le

-- HiddenDegree/ShortWitness.lean
#print axioms HiddenDegree.Enumeration.ShortWitness.splice
#private_axioms HiddenDegree.Enumeration.ShortWitness.tag_distinct
#print axioms HiddenDegree.Enumeration.ShortWitness.bound
#private_axioms HiddenDegree.Enumeration.ShortWitness.travel
#print axioms HiddenDegree.Enumeration.ShortWitness.storage

-- HiddenDegree/SimplexRealization.lean
#print axioms HiddenDegree.SimplexRealization.hits_interior_of_fixed_point

-- HiddenDegree/SingletonPairing.lean
#print axioms HiddenDegree.Pairing.singleton_penalty

-- HiddenDegree/SmallCaps.lean
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c1p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c1p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c1p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c1p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c1p1Lower
#print axioms HiddenDegree.Enumeration.Packed.SmallCaps.cap_1
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c2p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c2p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c2p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c2p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c2p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c2p1Lower
#print axioms HiddenDegree.Enumeration.Packed.SmallCaps.cap_2
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c3p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c3p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c3p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c3p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c3p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c3p1Lower
#print axioms HiddenDegree.Enumeration.Packed.SmallCaps.cap_3
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c4p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c4p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c4p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c4p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c4p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c4p1Lower
#print axioms HiddenDegree.Enumeration.Packed.SmallCaps.cap_4
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c5p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c5p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c5p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c5p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c5p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c5p1Lower
#print axioms HiddenDegree.Enumeration.Packed.SmallCaps.cap_5
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c6p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c6p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c6p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c6p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c6p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c6p1Lower
#print axioms HiddenDegree.Enumeration.Packed.SmallCaps.cap_6
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c7p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c7p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c7p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c7p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c7p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c7p1Lower
#print axioms HiddenDegree.Enumeration.Packed.SmallCaps.cap_7
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c8p0Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c8p0Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c8p0Lower
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c8p1Cert
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c8p1Upper
#private_axioms HiddenDegree.Enumeration.Packed.SmallCaps.c8p1Lower
#print axioms HiddenDegree.Enumeration.Packed.SmallCaps.cap_8

-- HiddenDegree/SmallLadderDegrees.lean
#print axioms HiddenDegree.SmallLadderDegrees.odd_lower
#print axioms HiddenDegree.SmallLadderDegrees.even_lower
#print axioms HiddenDegree.SmallLadderDegrees.label_eq
#print axioms HiddenDegree.SmallLadderDegrees.even_eq
#print axioms HiddenDegree.SmallLadderDegrees.assemble

-- HiddenDegree/SpanningTrees.lean
#print axioms HiddenDegree.MidpointGraphs.mst_attained
#private_axioms HiddenDegree.MidpointGraphs.links_allowed
#private_axioms HiddenDegree.MidpointGraphs.insert_cost
#private_axioms HiddenDegree.MidpointGraphs.links_cost_aux
#private_axioms HiddenDegree.MidpointGraphs.chain_reaches
#private_axioms HiddenDegree.MidpointGraphs.ofEdges_mono
#private_axioms HiddenDegree.MidpointGraphs.augment
#print axioms HiddenDegree.MidpointGraphs.mst_le
#print axioms HiddenDegree.MidpointGraphs.midpoint_closed_graphs

-- HiddenDegree/SpectrumCounts.lean
#private_axioms HiddenDegree.Enumeration.Projected.bits_spec
#print axioms HiddenDegree.Enumeration.Projected.support_bit
#private_axioms HiddenDegree.Enumeration.Projected.eq_support
#print axioms HiddenDegree.Enumeration.Projected.addresses_iff
#print axioms HiddenDegree.Enumeration.Projected.cardinality_of_checked
#print axioms HiddenDegree.Enumeration.Projected.within_peak
#print axioms HiddenDegree.Enumeration.Projected.covers_peak

-- HiddenDegree/StabilityLoss.lean
#print axioms HiddenDegree.StabilityLoss.allowed_loss
#private_axioms HiddenDegree.StabilityLoss.odd_card
#print axioms HiddenDegree.StabilityLoss.missing_bound
#private_axioms HiddenDegree.StabilityLoss.interior_iff
#print axioms HiddenDegree.StabilityLoss.interior_bounds

-- HiddenDegree/SubtreeMinimum.lean
#private_axioms HiddenDegree.SubtreeMinimum.walk_subgraph
#print axioms HiddenDegree.SubtreeMinimum.attainable
#print axioms HiddenDegree.SubtreeMinimum.open_identity
#print axioms HiddenDegree.SubtreeMinimum.odd_degree
#print axioms HiddenDegree.SubtreeMinimum.even_degree
#print axioms HiddenDegree.SubtreeMinimum.defect

-- HiddenDegree/SubtreeTraversal.lean
#print axioms HiddenDegree.SubtreeTraversal.uses_bridge
#print axioms HiddenDegree.SubtreeTraversal.exact_traversal

-- HiddenDegree/SuccessiveCaps.lean
#print axioms HiddenDegree.Enumeration.Projected.previous_support
#print axioms HiddenDegree.Enumeration.Projected.from_previous

-- HiddenDegree/TargetPotential.lean
#print axioms HiddenDegree.TargetPotential.lower

-- HiddenDegree/TentEquality.lean
#print axioms HiddenDegree.TentEquality.mem_oddSums
#print axioms HiddenDegree.TentEquality.total_received
#print axioms HiddenDegree.TentEquality.loss_budget
#print axioms HiddenDegree.TentEquality.equality

-- HiddenDegree/TentWeights.lean
#print axioms HiddenDegree.TentWeights.loss
#print axioms HiddenDegree.TentWeights.cost_le_tent
#print axioms HiddenDegree.TentWeights.even_cost_zero
#print axioms HiddenDegree.TentWeights.odd_tent_sum
#print axioms HiddenDegree.TentWeights.all_tent_sum
#print axioms HiddenDegree.TentWeights.reachable_bill_upper

-- HiddenDegree/TerminalBudgets.lean
#print axioms HiddenDegree.Enumeration.invariant
#print axioms HiddenDegree.Enumeration.within_iff_degree
#print axioms HiddenDegree.Enumeration.exact_height_cap
#print axioms HiddenDegree.Enumeration.premark

-- HiddenDegree/TerminalProjection.lean
#print axioms HiddenDegree.Enumeration.Projected.project_bit
#print axioms HiddenDegree.Enumeration.Projected.index_iff
#print axioms HiddenDegree.Enumeration.Projected.project_mark
#print axioms HiddenDegree.Enumeration.Projected.project_push
#private_axioms HiddenDegree.Enumeration.Projected.endLabel
#private_axioms HiddenDegree.Enumeration.Projected.bottom_bits
#print axioms HiddenDegree.Enumeration.Projected.terminal_injective

-- HiddenDegree/TernaryStars.lean
#print axioms HiddenDegree.TernaryStars.leaf_midpoint
#private_axioms HiddenDegree.TernaryStars.encode_cons
#print axioms HiddenDegree.TernaryStars.mem_digits
#print axioms HiddenDegree.TernaryStars.mem_heights
#private_axioms HiddenDegree.TernaryStars.blocks
#print axioms HiddenDegree.TernaryStars.cardinal
#print axioms HiddenDegree.TernaryStars.digit_half
#print axioms HiddenDegree.TernaryStars.free_digits
#print axioms HiddenDegree.TernaryStars.free_heights
#private_axioms HiddenDegree.TernaryStars.sum_digits
#private_axioms HiddenDegree.TernaryStars.extrema
#print axioms HiddenDegree.TernaryStars.exact_family

-- HiddenDegree/ThirteenEndpoints.lean
#print axioms HiddenDegree.Enumeration.Projected.join_thirteen
#print axioms HiddenDegree.Enumeration.Projected.close_thirteen

-- HiddenDegree/TreeBridgeTravel.lean
#print axioms HiddenDegree.TreeBridgeTravel.twice
#print axioms HiddenDegree.TreeBridgeTravel.closed_counts
#print axioms HiddenDegree.TreeBridgeTravel.edge_weight_lower

-- HiddenDegree/TreeWitnessBill.lean
#private_axioms HiddenDegree.TreeWitnessBill.parity_split
#print axioms HiddenDegree.TreeWitnessBill.combined

-- HiddenDegree/TurningMass.lean
#print axioms HiddenDegree.EventSides.turn_mass
#print axioms HiddenDegree.EventSides.turn_mass_with_multiplicity
#print axioms HiddenDegree.EventSides.summed_turn_charge

-- HiddenDegree/TurningPointMinimum.lean
#private_axioms HiddenDegree.ContinuousTurns.one_turn
#private_axioms HiddenDegree.ContinuousTurns.no_turns
#print axioms HiddenDegree.ContinuousTurns.realizing_continuous_map
#print axioms HiddenDegree.ContinuousTurns.proposition_two_two

-- HiddenDegree/TwoPoleDegree.lean
#private_axioms HiddenDegree.TwoPoleDegree.project_double
#private_axioms HiddenDegree.TwoPoleDegree.project_step
#private_axioms HiddenDegree.TwoPoleDegree.projected
#private_axioms HiddenDegree.TwoPoleDegree.projecting_labels
#private_axioms HiddenDegree.TwoPoleDegree.project_tour
#print axioms HiddenDegree.TwoPoleDegree.realizable
#print axioms HiddenDegree.TwoPoleDegree.formal_heights
#print axioms HiddenDegree.TwoPoleDegree.all_reachable
#private_axioms HiddenDegree.TwoPoleDegree.attach_pendant
#print axioms HiddenDegree.TwoPoleDegree.maximum_count
#print axioms HiddenDegree.TwoPoleDegree.exact_degree
#print axioms HiddenDegree.TwoPoleDegree.scaled_pendant_formula

-- HiddenDegree/UniformTreeBound.lean
#print axioms HiddenDegree.MidpointGraphs.reachable_tree_bound
#print axioms HiddenDegree.MidpointGraphs.reachable_tree_uniform_subquadratic

-- HiddenDegree/UpwardEnumeration.lean
#print axioms HiddenDegree.Enumeration.upward_append
#print axioms HiddenDegree.Enumeration.within_step
#print axioms HiddenDegree.Enumeration.height_bound
#print axioms HiddenDegree.Enumeration.rank_decreases
#print axioms HiddenDegree.Enumeration.table_correct

-- HiddenDegree/Walk.lean
#print axioms HiddenDegree.Walk.sameSupport_iff
#print axioms HiddenDegree.Walk.emissions_shift
#print axioms HiddenDegree.Walk.midpoint
#print axioms HiddenDegree.Walk.omit_stationary_emissions
#print axioms HiddenDegree.Walk.omit_stationary_length
#print axioms HiddenDegree.Walk.mem_formalVertices
#print axioms HiddenDegree.Walk.Reaches.formal
#print axioms HiddenDegree.Walk.Reaches.mono
#print axioms HiddenDegree.Walk.Reaches.trans
#print axioms HiddenDegree.Walk.opens_component
#print axioms HiddenDegree.Walk.vertex_emission
#print axioms HiddenDegree.Walk.walk_vertices_reachable
#print axioms HiddenDegree.Walk.reachable_in_closed
#print axioms HiddenDegree.Walk.mem_representatives

-- HiddenDegree/WalkLowerBound.lean
#print axioms HiddenDegree.Walk.step_data
#print axioms HiddenDegree.Walk.tags_of_emission
#print axioms HiddenDegree.Walk.entered
#print axioms HiddenDegree.Walk.departed
#print axioms HiddenDegree.Walk.bill_erase_le
#print axioms HiddenDegree.Walk.cover_lower_bound

-- HiddenDegree/WalkRealizability.lean
#print axioms HiddenDegree.Walk.endpoint_append
#print axioms HiddenDegree.Walk.mem_emissions_append
#print axioms HiddenDegree.Walk.valid_append
#print axioms HiddenDegree.Walk.enclose
#print axioms HiddenDegree.Walk.collect_sum
#print axioms HiddenDegree.Walk.collect_many
#print axioms HiddenDegree.Walk.emission_representation
#print axioms HiddenDegree.Walk.root_component_criterion
#print axioms HiddenDegree.Walk.insertion_realizable

-- HiddenDegree/WalkRealization.lean
#private_axioms HiddenDegree.WalkRealization.values_length
#private_axioms HiddenDegree.WalkRealization.descent_cons
#private_axioms HiddenDegree.WalkRealization.descent_pairs
#private_axioms HiddenDegree.WalkRealization.cast_peaks
#private_axioms HiddenDegree.WalkRealization.turns_of_alternating
#print axioms HiddenDegree.WalkRealization.realize_pairs
#private_axioms HiddenDegree.WalkRealization.weightSum_perm
#print axioms HiddenDegree.WalkRealization.walk_to_polynomial_profile
#print axioms HiddenDegree.WalkRealization.walk_to_polynomial
#print axioms HiddenDegree.WalkRealization.representing_polynomial
#print axioms HiddenDegree.WalkRealization.realizable_iff_represents
#print axioms HiddenDegree.WalkRealization.minimumDegree_eq_one_add_shortest

-- HiddenDegree/WalkToGraphTrace.lean
#print axioms HiddenDegree.WalkToGraphTrace.convert
