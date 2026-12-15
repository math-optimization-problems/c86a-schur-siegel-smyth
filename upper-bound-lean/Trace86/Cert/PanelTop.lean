module

public import Trace86.Cert.PanelTop00
public import Trace86.Cert.PanelTop01
public import Trace86.Cert.PanelTop02
public import Trace86.Cert.PanelTop03

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem topDesc_0 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [] = topNode_0 := rfl
private theorem topDesc_1 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false] = topNode_1 := by
  rw [show ([false] : List Bool) = [] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_0]
  exact checkUpperTopSplit_left topSplit_0
private theorem topDesc_2 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true] = topNode_2 := by
  rw [show ([true] : List Bool) = [] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_0]
  exact checkUpperTopSplit_right topSplit_0
private theorem topDesc_3 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false] = topNode_3 := by
  rw [show ([false, false] : List Bool) = [false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_1]
  exact checkUpperTopSplit_left topSplit_1
private theorem topDesc_4 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true] = topNode_4 := by
  rw [show ([false, true] : List Bool) = [false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_1]
  exact checkUpperTopSplit_right topSplit_1
private theorem topDesc_5 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false] = topNode_5 := by
  rw [show ([true, false] : List Bool) = [true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_2]
  exact checkUpperTopStep_eq topStep_2
private theorem topDesc_6 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false] = topNode_6 := by
  rw [show ([false, false, false] : List Bool) = [false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_3]
  exact checkUpperTopSplit_left topSplit_3
private theorem topDesc_7 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true] = topNode_7 := by
  rw [show ([false, false, true] : List Bool) = [false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_3]
  exact checkUpperTopSplit_right topSplit_3
private theorem topDesc_8 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false] = topNode_8 := by
  rw [show ([false, true, false] : List Bool) = [false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_4]
  exact checkUpperTopSplit_left topSplit_4
private theorem topDesc_9 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true] = topNode_9 := by
  rw [show ([false, true, true] : List Bool) = [false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_4]
  exact checkUpperTopSplit_right topSplit_4
private theorem topDesc_10 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false] = topNode_10 := by
  rw [show ([true, false, false] : List Bool) = [true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_5]
  exact checkUpperTopSplit_left topSplit_5
private theorem topDesc_11 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true] = topNode_11 := by
  rw [show ([true, false, true] : List Bool) = [true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_5]
  exact checkUpperTopSplit_right topSplit_5
private theorem topDesc_12 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false] = topNode_12 := by
  rw [show ([false, false, false, false] : List Bool) = [false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_6]
  exact checkUpperTopSplit_left topSplit_6
private theorem topDesc_13 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true] = topNode_13 := by
  rw [show ([false, false, false, true] : List Bool) = [false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_6]
  exact checkUpperTopSplit_right topSplit_6
private theorem topDesc_14 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false] = topNode_14 := by
  rw [show ([false, false, true, false] : List Bool) = [false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_7]
  exact checkUpperTopSplit_left topSplit_7
private theorem topDesc_15 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true] = topNode_15 := by
  rw [show ([false, false, true, true] : List Bool) = [false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_7]
  exact checkUpperTopSplit_right topSplit_7
private theorem topDesc_16 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false] = topNode_16 := by
  rw [show ([false, true, false, false] : List Bool) = [false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_8]
  exact checkUpperTopSplit_left topSplit_8
private theorem topDesc_17 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true] = topNode_17 := by
  rw [show ([false, true, false, true] : List Bool) = [false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_8]
  exact checkUpperTopSplit_right topSplit_8
private theorem topDesc_18 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false] = topNode_18 := by
  rw [show ([false, true, true, false] : List Bool) = [false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_9]
  exact checkUpperTopSplit_left topSplit_9
private theorem topDesc_19 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true] = topNode_19 := by
  rw [show ([false, true, true, true] : List Bool) = [false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_9]
  exact checkUpperTopSplit_right topSplit_9
private theorem topDesc_20 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false] = topNode_20 := by
  rw [show ([true, false, false, false] : List Bool) = [true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_10]
  exact checkUpperTopSplit_left topSplit_10
private theorem topDesc_21 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true] = topNode_21 := by
  rw [show ([true, false, false, true] : List Bool) = [true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_10]
  exact checkUpperTopSplit_right topSplit_10
private theorem topDesc_22 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, false] = topNode_22 := by
  rw [show ([true, false, true, false] : List Bool) = [true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_11]
  exact checkUpperTopSplit_left topSplit_11
private theorem topDesc_23 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, true] = topNode_23 := by
  rw [show ([true, false, true, true] : List Bool) = [true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_11]
  exact checkUpperTopSplit_right topSplit_11
private theorem topDesc_24 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false] = topNode_24 := by
  rw [show ([false, false, false, false, false] : List Bool) = [false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_12]
  exact checkUpperTopSplit_left topSplit_12
private theorem topDesc_25 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true] = topNode_25 := by
  rw [show ([false, false, false, false, true] : List Bool) = [false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_12]
  exact checkUpperTopSplit_right topSplit_12
private theorem topDesc_26 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false] = topNode_26 := by
  rw [show ([false, false, false, true, false] : List Bool) = [false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_13]
  exact checkUpperTopSplit_left topSplit_13
private theorem topDesc_27 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, true] = topNode_27 := by
  rw [show ([false, false, false, true, true] : List Bool) = [false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_13]
  exact checkUpperTopSplit_right topSplit_13
private theorem topDesc_28 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, false] = topNode_28 := by
  rw [show ([false, false, true, false, false] : List Bool) = [false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_14]
  exact checkUpperTopSplit_left topSplit_14
private theorem topDesc_29 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true] = topNode_29 := by
  rw [show ([false, false, true, false, true] : List Bool) = [false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_14]
  exact checkUpperTopSplit_right topSplit_14
private theorem topDesc_30 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false] = topNode_30 := by
  rw [show ([false, false, true, true, false] : List Bool) = [false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_15]
  exact checkUpperTopSplit_left topSplit_15
private theorem topDesc_31 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true] = topNode_31 := by
  rw [show ([false, false, true, true, true] : List Bool) = [false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_15]
  exact checkUpperTopSplit_right topSplit_15
private theorem topDesc_32 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false] = topNode_32 := by
  rw [show ([false, true, false, false, false] : List Bool) = [false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_16]
  exact checkUpperTopSplit_left topSplit_16
private theorem topDesc_33 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true] = topNode_33 := by
  rw [show ([false, true, false, false, true] : List Bool) = [false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_16]
  exact checkUpperTopSplit_right topSplit_16
private theorem topDesc_34 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, false] = topNode_34 := by
  rw [show ([false, true, false, true, false] : List Bool) = [false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_17]
  exact checkUpperTopSplit_left topSplit_17
private theorem topDesc_35 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true] = topNode_35 := by
  rw [show ([false, true, false, true, true] : List Bool) = [false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_17]
  exact checkUpperTopSplit_right topSplit_17
private theorem topDesc_36 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false] = topNode_36 := by
  rw [show ([false, true, true, false, false] : List Bool) = [false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_18]
  exact checkUpperTopSplit_left topSplit_18
private theorem topDesc_37 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true] = topNode_37 := by
  rw [show ([false, true, true, false, true] : List Bool) = [false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_18]
  exact checkUpperTopSplit_right topSplit_18
private theorem topDesc_38 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false] = topNode_38 := by
  rw [show ([false, true, true, true, false] : List Bool) = [false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_19]
  exact checkUpperTopSplit_left topSplit_19
private theorem topDesc_39 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true] = topNode_39 := by
  rw [show ([false, true, true, true, true] : List Bool) = [false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_19]
  exact checkUpperTopSplit_right topSplit_19
private theorem topDesc_40 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false] = topNode_40 := by
  rw [show ([true, false, false, false, false] : List Bool) = [true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_20]
  exact checkUpperTopSplit_left topSplit_20
private theorem topDesc_41 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, true] = topNode_41 := by
  rw [show ([true, false, false, false, true] : List Bool) = [true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_20]
  exact checkUpperTopSplit_right topSplit_20
private theorem topDesc_42 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, false] = topNode_42 := by
  rw [show ([true, false, false, true, false] : List Bool) = [true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_21]
  exact checkUpperTopSplit_left topSplit_21
private theorem topDesc_43 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true] = topNode_43 := by
  rw [show ([true, false, false, true, true] : List Bool) = [true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_21]
  exact checkUpperTopSplit_right topSplit_21
private theorem topDesc_44 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, false, false] = topNode_44 := by
  rw [show ([true, false, true, false, false] : List Bool) = [true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_22]
  exact checkUpperTopSplit_left topSplit_22
private theorem topDesc_45 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, false, true] = topNode_45 := by
  rw [show ([true, false, true, false, true] : List Bool) = [true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_22]
  exact checkUpperTopSplit_right topSplit_22
private theorem topDesc_46 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, true, false] = topNode_46 := by
  rw [show ([true, false, true, true, false] : List Bool) = [true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_23]
  exact checkUpperTopStep_eq topStep_23
private theorem topDesc_47 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false] = topNode_47 := by
  rw [show ([false, false, false, false, false, false] : List Bool) = [false, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_24]
  exact checkUpperTopSplit_left topSplit_24
private theorem topDesc_48 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true] = topNode_48 := by
  rw [show ([false, false, false, false, false, true] : List Bool) = [false, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_24]
  exact checkUpperTopSplit_right topSplit_24
private theorem topDesc_49 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false] = topNode_49 := by
  rw [show ([false, false, false, false, true, false] : List Bool) = [false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_25]
  exact checkUpperTopSplit_left topSplit_25
private theorem topDesc_50 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true] = topNode_50 := by
  rw [show ([false, false, false, false, true, true] : List Bool) = [false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_25]
  exact checkUpperTopSplit_right topSplit_25
private theorem topDesc_51 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false] = topNode_51 := by
  rw [show ([false, false, false, true, false, false] : List Bool) = [false, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_26]
  exact checkUpperTopSplit_left topSplit_26
private theorem topDesc_52 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true] = topNode_52 := by
  rw [show ([false, false, false, true, false, true] : List Bool) = [false, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_26]
  exact checkUpperTopSplit_right topSplit_26
private theorem topDesc_53 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, true, false] = topNode_53 := by
  rw [show ([false, false, false, true, true, false] : List Bool) = [false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_27]
  exact checkUpperTopSplit_left topSplit_27
private theorem topDesc_54 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, true, true] = topNode_54 := by
  rw [show ([false, false, false, true, true, true] : List Bool) = [false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_27]
  exact checkUpperTopSplit_right topSplit_27
private theorem topDesc_55 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, false, false] = topNode_55 := by
  rw [show ([false, false, true, false, false, false] : List Bool) = [false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_28]
  exact checkUpperTopSplit_left topSplit_28
private theorem topDesc_56 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, false, true] = topNode_56 := by
  rw [show ([false, false, true, false, false, true] : List Bool) = [false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_28]
  exact checkUpperTopSplit_right topSplit_28
private theorem topDesc_57 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false] = topNode_57 := by
  rw [show ([false, false, true, false, true, false] : List Bool) = [false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_29]
  exact checkUpperTopSplit_left topSplit_29
private theorem topDesc_58 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true] = topNode_58 := by
  rw [show ([false, false, true, false, true, true] : List Bool) = [false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_29]
  exact checkUpperTopSplit_right topSplit_29
private theorem topDesc_59 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, false] = topNode_59 := by
  rw [show ([false, false, true, true, false, false] : List Bool) = [false, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_30]
  exact checkUpperTopSplit_left topSplit_30
private theorem topDesc_60 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true] = topNode_60 := by
  rw [show ([false, false, true, true, false, true] : List Bool) = [false, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_30]
  exact checkUpperTopSplit_right topSplit_30
private theorem topDesc_61 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false] = topNode_61 := by
  rw [show ([false, false, true, true, true, false] : List Bool) = [false, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_31]
  exact checkUpperTopSplit_left topSplit_31
private theorem topDesc_62 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true] = topNode_62 := by
  rw [show ([false, false, true, true, true, true] : List Bool) = [false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_31]
  exact checkUpperTopSplit_right topSplit_31
private theorem topDesc_63 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, false] = topNode_63 := by
  rw [show ([false, true, false, false, false, false] : List Bool) = [false, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_32]
  exact checkUpperTopSplit_left topSplit_32
private theorem topDesc_64 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true] = topNode_64 := by
  rw [show ([false, true, false, false, false, true] : List Bool) = [false, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_32]
  exact checkUpperTopSplit_right topSplit_32
private theorem topDesc_65 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false] = topNode_65 := by
  rw [show ([false, true, false, false, true, false] : List Bool) = [false, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_33]
  exact checkUpperTopSplit_left topSplit_33
private theorem topDesc_66 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true] = topNode_66 := by
  rw [show ([false, true, false, false, true, true] : List Bool) = [false, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_33]
  exact checkUpperTopSplit_right topSplit_33
private theorem topDesc_67 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, false, false] = topNode_67 := by
  rw [show ([false, true, false, true, false, false] : List Bool) = [false, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_34]
  exact checkUpperTopSplit_left topSplit_34
private theorem topDesc_68 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, false, true] = topNode_68 := by
  rw [show ([false, true, false, true, false, true] : List Bool) = [false, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_34]
  exact checkUpperTopSplit_right topSplit_34
private theorem topDesc_69 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, false] = topNode_69 := by
  rw [show ([false, true, false, true, true, false] : List Bool) = [false, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_35]
  exact checkUpperTopSplit_left topSplit_35
private theorem topDesc_70 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true] = topNode_70 := by
  rw [show ([false, true, false, true, true, true] : List Bool) = [false, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_35]
  exact checkUpperTopSplit_right topSplit_35
private theorem topDesc_71 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false] = topNode_71 := by
  rw [show ([false, true, true, false, false, false] : List Bool) = [false, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_36]
  exact checkUpperTopSplit_left topSplit_36
private theorem topDesc_72 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, true] = topNode_72 := by
  rw [show ([false, true, true, false, false, true] : List Bool) = [false, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_36]
  exact checkUpperTopSplit_right topSplit_36
private theorem topDesc_73 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, false] = topNode_73 := by
  rw [show ([false, true, true, false, true, false] : List Bool) = [false, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_37]
  exact checkUpperTopSplit_left topSplit_37
private theorem topDesc_74 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true] = topNode_74 := by
  rw [show ([false, true, true, false, true, true] : List Bool) = [false, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_37]
  exact checkUpperTopSplit_right topSplit_37
private theorem topDesc_75 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false] = topNode_75 := by
  rw [show ([false, true, true, true, false, false] : List Bool) = [false, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_38]
  exact checkUpperTopSplit_left topSplit_38
private theorem topDesc_76 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true] = topNode_76 := by
  rw [show ([false, true, true, true, false, true] : List Bool) = [false, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_38]
  exact checkUpperTopSplit_right topSplit_38
private theorem topDesc_77 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, false] = topNode_77 := by
  rw [show ([false, true, true, true, true, false] : List Bool) = [false, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_39]
  exact checkUpperTopSplit_left topSplit_39
private theorem topDesc_78 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, true] = topNode_78 := by
  rw [show ([false, true, true, true, true, true] : List Bool) = [false, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_39]
  exact checkUpperTopSplit_right topSplit_39
private theorem topDesc_79 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, false] = topNode_79 := by
  rw [show ([true, false, false, false, false, false] : List Bool) = [true, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_40]
  exact checkUpperTopSplit_left topSplit_40
private theorem topDesc_80 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, true] = topNode_80 := by
  rw [show ([true, false, false, false, false, true] : List Bool) = [true, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_40]
  exact checkUpperTopSplit_right topSplit_40
private theorem topDesc_81 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, true, false] = topNode_81 := by
  rw [show ([true, false, false, false, true, false] : List Bool) = [true, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_41]
  exact checkUpperTopSplit_left topSplit_41
private theorem topDesc_82 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, true, true] = topNode_82 := by
  rw [show ([true, false, false, false, true, true] : List Bool) = [true, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_41]
  exact checkUpperTopSplit_right topSplit_41
private theorem topDesc_83 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, false, false] = topNode_83 := by
  rw [show ([true, false, false, true, false, false] : List Bool) = [true, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_42]
  exact checkUpperTopSplit_left topSplit_42
private theorem topDesc_84 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, false, true] = topNode_84 := by
  rw [show ([true, false, false, true, false, true] : List Bool) = [true, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_42]
  exact checkUpperTopSplit_right topSplit_42
private theorem topDesc_85 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, false] = topNode_85 := by
  rw [show ([true, false, false, true, true, false] : List Bool) = [true, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_43]
  exact checkUpperTopSplit_left topSplit_43
private theorem topDesc_86 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, true] = topNode_86 := by
  rw [show ([true, false, false, true, true, true] : List Bool) = [true, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_43]
  exact checkUpperTopSplit_right topSplit_43
private theorem topDesc_87 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, false, false, false] = topNode_87 := by
  rw [show ([true, false, true, false, false, false] : List Bool) = [true, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_44]
  exact checkUpperTopSplit_left topSplit_44
private theorem topDesc_88 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, false, false, true] = topNode_88 := by
  rw [show ([true, false, true, false, false, true] : List Bool) = [true, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_44]
  exact checkUpperTopSplit_right topSplit_44
private theorem topDesc_89 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, false, true, false] = topNode_89 := by
  rw [show ([true, false, true, false, true, false] : List Bool) = [true, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_45]
  exact checkUpperTopSplit_left topSplit_45
private theorem topDesc_90 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, false, true, true] = topNode_90 := by
  rw [show ([true, false, true, false, true, true] : List Bool) = [true, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_45]
  exact checkUpperTopSplit_right topSplit_45
private theorem topDesc_91 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, true, false, false] = topNode_91 := by
  rw [show ([true, false, true, true, false, false] : List Bool) = [true, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_46]
  exact checkUpperTopSplit_left topSplit_46
private theorem topDesc_92 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, true, true, false, true] = topNode_92 := by
  rw [show ([true, false, true, true, false, true] : List Bool) = [true, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_46]
  exact checkUpperTopSplit_right topSplit_46
private theorem topDesc_93 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false] = topNode_93 := by
  rw [show ([false, false, false, false, false, false, false] : List Bool) = [false, false, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_47]
  exact checkUpperTopSplit_left topSplit_47
private theorem topDesc_94 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true] = topNode_94 := by
  rw [show ([false, false, false, false, false, false, true] : List Bool) = [false, false, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_47]
  exact checkUpperTopSplit_right topSplit_47
private theorem topDesc_95 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false] = topNode_95 := by
  rw [show ([false, false, false, false, false, true, false] : List Bool) = [false, false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_48]
  exact checkUpperTopSplit_left topSplit_48
private theorem topDesc_96 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true] = topNode_96 := by
  rw [show ([false, false, false, false, false, true, true] : List Bool) = [false, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_48]
  exact checkUpperTopSplit_right topSplit_48
private theorem topDesc_97 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false] = topNode_97 := by
  rw [show ([false, false, false, false, true, false, false] : List Bool) = [false, false, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_49]
  exact checkUpperTopSplit_left topSplit_49
private theorem topDesc_98 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, true] = topNode_98 := by
  rw [show ([false, false, false, false, true, false, true] : List Bool) = [false, false, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_49]
  exact checkUpperTopSplit_right topSplit_49
private theorem topDesc_99 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, false] = topNode_99 := by
  rw [show ([false, false, false, false, true, true, false] : List Bool) = [false, false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_50]
  exact checkUpperTopSplit_left topSplit_50
private theorem topDesc_100 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true] = topNode_100 := by
  rw [show ([false, false, false, false, true, true, true] : List Bool) = [false, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_50]
  exact checkUpperTopSplit_right topSplit_50
private theorem topDesc_101 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false] = topNode_101 := by
  rw [show ([false, false, false, true, false, false, false] : List Bool) = [false, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_51]
  exact checkUpperTopSplit_left topSplit_51
private theorem topDesc_102 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true] = topNode_102 := by
  rw [show ([false, false, false, true, false, false, true] : List Bool) = [false, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_51]
  exact checkUpperTopSplit_right topSplit_51
private theorem topDesc_103 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false] = topNode_103 := by
  rw [show ([false, false, false, true, false, true, false] : List Bool) = [false, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_52]
  exact checkUpperTopSplit_left topSplit_52
private theorem topDesc_104 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true] = topNode_104 := by
  rw [show ([false, false, false, true, false, true, true] : List Bool) = [false, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_52]
  exact checkUpperTopSplit_right topSplit_52
private theorem topDesc_105 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, true, false, false] = topNode_105 := by
  rw [show ([false, false, false, true, true, false, false] : List Bool) = [false, false, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_53]
  exact checkUpperTopSplit_left topSplit_53
private theorem topDesc_106 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, true, false, true] = topNode_106 := by
  rw [show ([false, false, false, true, true, false, true] : List Bool) = [false, false, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_53]
  exact checkUpperTopSplit_right topSplit_53
private theorem topDesc_107 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, false] = topNode_107 := by
  rw [show ([false, false, true, false, true, false, false] : List Bool) = [false, false, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_57]
  exact checkUpperTopSplit_left topSplit_57
private theorem topDesc_108 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, true] = topNode_108 := by
  rw [show ([false, false, true, false, true, false, true] : List Bool) = [false, false, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_57]
  exact checkUpperTopSplit_right topSplit_57
private theorem topDesc_109 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, false] = topNode_109 := by
  rw [show ([false, false, true, false, true, true, false] : List Bool) = [false, false, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_58]
  exact checkUpperTopSplit_left topSplit_58
private theorem topDesc_110 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, true] = topNode_110 := by
  rw [show ([false, false, true, false, true, true, true] : List Bool) = [false, false, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_58]
  exact checkUpperTopSplit_right topSplit_58
private theorem topDesc_111 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, false, false] = topNode_111 := by
  rw [show ([false, false, true, true, false, false, false] : List Bool) = [false, false, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_59]
  exact checkUpperTopSplit_left topSplit_59
private theorem topDesc_112 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, false, true] = topNode_112 := by
  rw [show ([false, false, true, true, false, false, true] : List Bool) = [false, false, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_59]
  exact checkUpperTopSplit_right topSplit_59
private theorem topDesc_113 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false] = topNode_113 := by
  rw [show ([false, false, true, true, false, true, false] : List Bool) = [false, false, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_60]
  exact checkUpperTopSplit_left topSplit_60
private theorem topDesc_114 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, true] = topNode_114 := by
  rw [show ([false, false, true, true, false, true, true] : List Bool) = [false, false, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_60]
  exact checkUpperTopSplit_right topSplit_60
private theorem topDesc_115 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, false] = topNode_115 := by
  rw [show ([false, false, true, true, true, false, false] : List Bool) = [false, false, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_61]
  exact checkUpperTopSplit_left topSplit_61
private theorem topDesc_116 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, true] = topNode_116 := by
  rw [show ([false, false, true, true, true, false, true] : List Bool) = [false, false, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_61]
  exact checkUpperTopSplit_right topSplit_61
private theorem topDesc_117 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false] = topNode_117 := by
  rw [show ([false, false, true, true, true, true, false] : List Bool) = [false, false, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_62]
  exact checkUpperTopSplit_left topSplit_62
private theorem topDesc_118 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, true] = topNode_118 := by
  rw [show ([false, false, true, true, true, true, true] : List Bool) = [false, false, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_62]
  exact checkUpperTopSplit_right topSplit_62
private theorem topDesc_119 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, false, false] = topNode_119 := by
  rw [show ([false, true, false, false, false, false, false] : List Bool) = [false, true, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_63]
  exact checkUpperTopSplit_left topSplit_63
private theorem topDesc_120 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, false, true] = topNode_120 := by
  rw [show ([false, true, false, false, false, false, true] : List Bool) = [false, true, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_63]
  exact checkUpperTopSplit_right topSplit_63
private theorem topDesc_121 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, false] = topNode_121 := by
  rw [show ([false, true, false, false, false, true, false] : List Bool) = [false, true, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_64]
  exact checkUpperTopSplit_left topSplit_64
private theorem topDesc_122 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, true] = topNode_122 := by
  rw [show ([false, true, false, false, false, true, true] : List Bool) = [false, true, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_64]
  exact checkUpperTopSplit_right topSplit_64
private theorem topDesc_123 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, false] = topNode_123 := by
  rw [show ([false, true, false, false, true, false, false] : List Bool) = [false, true, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_65]
  exact checkUpperTopSplit_left topSplit_65
private theorem topDesc_124 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, true] = topNode_124 := by
  rw [show ([false, true, false, false, true, false, true] : List Bool) = [false, true, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_65]
  exact checkUpperTopSplit_right topSplit_65
private theorem topDesc_125 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, false] = topNode_125 := by
  rw [show ([false, true, false, false, true, true, false] : List Bool) = [false, true, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_66]
  exact checkUpperTopSplit_left topSplit_66
private theorem topDesc_126 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, true] = topNode_126 := by
  rw [show ([false, true, false, false, true, true, true] : List Bool) = [false, true, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_66]
  exact checkUpperTopSplit_right topSplit_66
private theorem topDesc_127 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, false, false] = topNode_127 := by
  rw [show ([false, true, false, true, true, false, false] : List Bool) = [false, true, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_69]
  exact checkUpperTopSplit_left topSplit_69
private theorem topDesc_128 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, false, true] = topNode_128 := by
  rw [show ([false, true, false, true, true, false, true] : List Bool) = [false, true, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_69]
  exact checkUpperTopSplit_right topSplit_69
private theorem topDesc_129 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, false] = topNode_129 := by
  rw [show ([false, true, false, true, true, true, false] : List Bool) = [false, true, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_70]
  exact checkUpperTopSplit_left topSplit_70
private theorem topDesc_130 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, true] = topNode_130 := by
  rw [show ([false, true, false, true, true, true, true] : List Bool) = [false, true, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_70]
  exact checkUpperTopSplit_right topSplit_70
private theorem topDesc_131 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, false] = topNode_131 := by
  rw [show ([false, true, true, false, false, false, false] : List Bool) = [false, true, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_71]
  exact checkUpperTopSplit_left topSplit_71
private theorem topDesc_132 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, true] = topNode_132 := by
  rw [show ([false, true, true, false, false, false, true] : List Bool) = [false, true, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_71]
  exact checkUpperTopSplit_right topSplit_71
private theorem topDesc_133 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, false] = topNode_133 := by
  rw [show ([false, true, true, false, true, true, false] : List Bool) = [false, true, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_74]
  exact checkUpperTopSplit_left topSplit_74
private theorem topDesc_134 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, true] = topNode_134 := by
  rw [show ([false, true, true, false, true, true, true] : List Bool) = [false, true, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_74]
  exact checkUpperTopSplit_right topSplit_74
private theorem topDesc_135 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, false] = topNode_135 := by
  rw [show ([false, true, true, true, false, false, false] : List Bool) = [false, true, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_75]
  exact checkUpperTopSplit_left topSplit_75
private theorem topDesc_136 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, true] = topNode_136 := by
  rw [show ([false, true, true, true, false, false, true] : List Bool) = [false, true, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_75]
  exact checkUpperTopSplit_right topSplit_75
private theorem topDesc_137 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, false] = topNode_137 := by
  rw [show ([false, true, true, true, false, true, false] : List Bool) = [false, true, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_76]
  exact checkUpperTopSplit_left topSplit_76
private theorem topDesc_138 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, true] = topNode_138 := by
  rw [show ([false, true, true, true, false, true, true] : List Bool) = [false, true, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_76]
  exact checkUpperTopSplit_right topSplit_76
private theorem topDesc_139 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, false, false] = topNode_139 := by
  rw [show ([false, true, true, true, true, false, false] : List Bool) = [false, true, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_77]
  exact checkUpperTopSplit_left topSplit_77
private theorem topDesc_140 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, false, true] = topNode_140 := by
  rw [show ([false, true, true, true, true, false, true] : List Bool) = [false, true, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_77]
  exact checkUpperTopSplit_right topSplit_77
private theorem topDesc_141 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, true, false] = topNode_141 := by
  rw [show ([false, true, true, true, true, true, false] : List Bool) = [false, true, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_78]
  exact checkUpperTopSplit_left topSplit_78
private theorem topDesc_142 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, true, true] = topNode_142 := by
  rw [show ([false, true, true, true, true, true, true] : List Bool) = [false, true, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_78]
  exact checkUpperTopSplit_right topSplit_78
private theorem topDesc_143 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, false, false] = topNode_143 := by
  rw [show ([true, false, false, false, false, false, false] : List Bool) = [true, false, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_79]
  exact checkUpperTopSplit_left topSplit_79
private theorem topDesc_144 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, false, true] = topNode_144 := by
  rw [show ([true, false, false, false, false, false, true] : List Bool) = [true, false, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_79]
  exact checkUpperTopSplit_right topSplit_79
private theorem topDesc_145 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, true, false] = topNode_145 := by
  rw [show ([true, false, false, false, false, true, false] : List Bool) = [true, false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_80]
  exact checkUpperTopSplit_left topSplit_80
private theorem topDesc_146 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, true, true] = topNode_146 := by
  rw [show ([true, false, false, false, false, true, true] : List Bool) = [true, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_80]
  exact checkUpperTopSplit_right topSplit_80
private theorem topDesc_147 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, true, false, false] = topNode_147 := by
  rw [show ([true, false, false, false, true, false, false] : List Bool) = [true, false, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_81]
  exact checkUpperTopSplit_left topSplit_81
private theorem topDesc_148 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, true, false, true] = topNode_148 := by
  rw [show ([true, false, false, false, true, false, true] : List Bool) = [true, false, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_81]
  exact checkUpperTopSplit_right topSplit_81
private theorem topDesc_149 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, false, false, false] = topNode_149 := by
  rw [show ([true, false, false, true, false, false, false] : List Bool) = [true, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_83]
  exact checkUpperTopSplit_left topSplit_83
private theorem topDesc_150 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, false, false, true] = topNode_150 := by
  rw [show ([true, false, false, true, false, false, true] : List Bool) = [true, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_83]
  exact checkUpperTopSplit_right topSplit_83
private theorem topDesc_151 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, false, true, false] = topNode_151 := by
  rw [show ([true, false, false, true, false, true, false] : List Bool) = [true, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_84]
  exact checkUpperTopSplit_left topSplit_84
private theorem topDesc_152 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, false, true, true] = topNode_152 := by
  rw [show ([true, false, false, true, false, true, true] : List Bool) = [true, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_84]
  exact checkUpperTopSplit_right topSplit_84
private theorem topDesc_153 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, false, false] = topNode_153 := by
  rw [show ([true, false, false, true, true, false, false] : List Bool) = [true, false, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_85]
  exact checkUpperTopSplit_left topSplit_85
private theorem topDesc_154 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, false, true] = topNode_154 := by
  rw [show ([true, false, false, true, true, false, true] : List Bool) = [true, false, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_85]
  exact checkUpperTopSplit_right topSplit_85
private theorem topDesc_155 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, true, false] = topNode_155 := by
  rw [show ([true, false, false, true, true, true, false] : List Bool) = [true, false, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_86]
  exact checkUpperTopSplit_left topSplit_86
private theorem topDesc_156 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, true, true] = topNode_156 := by
  rw [show ([true, false, false, true, true, true, true] : List Bool) = [true, false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_86]
  exact checkUpperTopSplit_right topSplit_86
private theorem topDesc_157 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, false] = topNode_157 := by
  rw [show ([false, false, false, false, false, false, false, false] : List Bool) = [false, false, false, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_93]
  exact checkUpperTopSplit_left topSplit_93
private theorem topDesc_158 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, true] = topNode_158 := by
  rw [show ([false, false, false, false, false, false, false, true] : List Bool) = [false, false, false, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_93]
  exact checkUpperTopSplit_right topSplit_93
private theorem topDesc_159 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false] = topNode_159 := by
  rw [show ([false, false, false, false, false, false, true, false] : List Bool) = [false, false, false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_94]
  exact checkUpperTopSplit_left topSplit_94
private theorem topDesc_160 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true] = topNode_160 := by
  rw [show ([false, false, false, false, false, false, true, true] : List Bool) = [false, false, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_94]
  exact checkUpperTopSplit_right topSplit_94
private theorem topDesc_161 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false] = topNode_161 := by
  rw [show ([false, false, false, false, false, true, false, false] : List Bool) = [false, false, false, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_95]
  exact checkUpperTopSplit_left topSplit_95
private theorem topDesc_162 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, true] = topNode_162 := by
  rw [show ([false, false, false, false, false, true, false, true] : List Bool) = [false, false, false, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_95]
  exact checkUpperTopSplit_right topSplit_95
private theorem topDesc_163 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, false] = topNode_163 := by
  rw [show ([false, false, false, false, false, true, true, false] : List Bool) = [false, false, false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_96]
  exact checkUpperTopSplit_left topSplit_96
private theorem topDesc_164 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, true] = topNode_164 := by
  rw [show ([false, false, false, false, false, true, true, true] : List Bool) = [false, false, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_96]
  exact checkUpperTopSplit_right topSplit_96
private theorem topDesc_165 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, false] = topNode_165 := by
  rw [show ([false, false, false, false, true, false, false, false] : List Bool) = [false, false, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_97]
  exact checkUpperTopSplit_left topSplit_97
private theorem topDesc_166 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true] = topNode_166 := by
  rw [show ([false, false, false, false, true, false, false, true] : List Bool) = [false, false, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_97]
  exact checkUpperTopSplit_right topSplit_97
private theorem topDesc_167 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, true, false] = topNode_167 := by
  rw [show ([false, false, false, false, true, false, true, false] : List Bool) = [false, false, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_98]
  exact checkUpperTopSplit_left topSplit_98
private theorem topDesc_168 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, true, true] = topNode_168 := by
  rw [show ([false, false, false, false, true, false, true, true] : List Bool) = [false, false, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_98]
  exact checkUpperTopSplit_right topSplit_98
private theorem topDesc_169 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, false] = topNode_169 := by
  rw [show ([false, false, false, false, true, true, true, false] : List Bool) = [false, false, false, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_100]
  exact checkUpperTopSplit_left topSplit_100
private theorem topDesc_170 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, true] = topNode_170 := by
  rw [show ([false, false, false, false, true, true, true, true] : List Bool) = [false, false, false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_100]
  exact checkUpperTopSplit_right topSplit_100
private theorem topDesc_171 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, false] = topNode_171 := by
  rw [show ([false, false, false, true, false, false, false, false] : List Bool) = [false, false, false, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_101]
  exact checkUpperTopSplit_left topSplit_101
private theorem topDesc_172 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, true] = topNode_172 := by
  rw [show ([false, false, false, true, false, false, false, true] : List Bool) = [false, false, false, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_101]
  exact checkUpperTopSplit_right topSplit_101
private theorem topDesc_173 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, false] = topNode_173 := by
  rw [show ([false, false, false, true, false, false, true, false] : List Bool) = [false, false, false, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_102]
  exact checkUpperTopSplit_left topSplit_102
private theorem topDesc_174 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, true] = topNode_174 := by
  rw [show ([false, false, false, true, false, false, true, true] : List Bool) = [false, false, false, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_102]
  exact checkUpperTopSplit_right topSplit_102
private theorem topDesc_175 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, false] = topNode_175 := by
  rw [show ([false, false, false, true, false, true, false, false] : List Bool) = [false, false, false, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_103]
  exact checkUpperTopSplit_left topSplit_103
private theorem topDesc_176 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, true] = topNode_176 := by
  rw [show ([false, false, false, true, false, true, false, true] : List Bool) = [false, false, false, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_103]
  exact checkUpperTopSplit_right topSplit_103
private theorem topDesc_177 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, false] = topNode_177 := by
  rw [show ([false, false, false, true, false, true, true, false] : List Bool) = [false, false, false, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_104]
  exact checkUpperTopSplit_left topSplit_104
private theorem topDesc_178 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, true] = topNode_178 := by
  rw [show ([false, false, false, true, false, true, true, true] : List Bool) = [false, false, false, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_104]
  exact checkUpperTopSplit_right topSplit_104
private theorem topDesc_179 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, true, false, false, false] = topNode_179 := by
  rw [show ([false, false, false, true, true, false, false, false] : List Bool) = [false, false, false, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_105]
  exact checkUpperTopSplit_left topSplit_105
private theorem topDesc_180 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, true, false, false, true] = topNode_180 := by
  rw [show ([false, false, false, true, true, false, false, true] : List Bool) = [false, false, false, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_105]
  exact checkUpperTopSplit_right topSplit_105
private theorem topDesc_181 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, false, false] = topNode_181 := by
  rw [show ([false, false, true, false, true, false, false, false] : List Bool) = [false, false, true, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_107]
  exact checkUpperTopSplit_left topSplit_107
private theorem topDesc_182 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, false, true] = topNode_182 := by
  rw [show ([false, false, true, false, true, false, false, true] : List Bool) = [false, false, true, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_107]
  exact checkUpperTopSplit_right topSplit_107
private theorem topDesc_183 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, true, false] = topNode_183 := by
  rw [show ([false, false, true, false, true, false, true, false] : List Bool) = [false, false, true, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_108]
  exact checkUpperTopSplit_left topSplit_108
private theorem topDesc_184 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, true, true] = topNode_184 := by
  rw [show ([false, false, true, false, true, false, true, true] : List Bool) = [false, false, true, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_108]
  exact checkUpperTopSplit_right topSplit_108
private theorem topDesc_185 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, false, false] = topNode_185 := by
  rw [show ([false, false, true, false, true, true, false, false] : List Bool) = [false, false, true, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_109]
  exact checkUpperTopSplit_left topSplit_109
private theorem topDesc_186 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, false, true] = topNode_186 := by
  rw [show ([false, false, true, false, true, true, false, true] : List Bool) = [false, false, true, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_109]
  exact checkUpperTopSplit_right topSplit_109
private theorem topDesc_187 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, true, false] = topNode_187 := by
  rw [show ([false, false, true, false, true, true, true, false] : List Bool) = [false, false, true, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_110]
  exact checkUpperTopSplit_left topSplit_110
private theorem topDesc_188 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, true, true] = topNode_188 := by
  rw [show ([false, false, true, false, true, true, true, true] : List Bool) = [false, false, true, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_110]
  exact checkUpperTopSplit_right topSplit_110
private theorem topDesc_189 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, false] = topNode_189 := by
  rw [show ([false, false, true, true, false, true, false, false] : List Bool) = [false, false, true, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_113]
  exact checkUpperTopSplit_left topSplit_113
private theorem topDesc_190 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, true] = topNode_190 := by
  rw [show ([false, false, true, true, false, true, false, true] : List Bool) = [false, false, true, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_113]
  exact checkUpperTopSplit_right topSplit_113
private theorem topDesc_191 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, true, false] = topNode_191 := by
  rw [show ([false, false, true, true, false, true, true, false] : List Bool) = [false, false, true, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_114]
  exact checkUpperTopSplit_left topSplit_114
private theorem topDesc_192 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, true, true] = topNode_192 := by
  rw [show ([false, false, true, true, false, true, true, true] : List Bool) = [false, false, true, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_114]
  exact checkUpperTopSplit_right topSplit_114
private theorem topDesc_193 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, false, false] = topNode_193 := by
  rw [show ([false, false, true, true, true, false, false, false] : List Bool) = [false, false, true, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_115]
  exact checkUpperTopSplit_left topSplit_115
private theorem topDesc_194 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, false, true] = topNode_194 := by
  rw [show ([false, false, true, true, true, false, false, true] : List Bool) = [false, false, true, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_115]
  exact checkUpperTopSplit_right topSplit_115
private theorem topDesc_195 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, true, false] = topNode_195 := by
  rw [show ([false, false, true, true, true, false, true, false] : List Bool) = [false, false, true, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_116]
  exact checkUpperTopSplit_left topSplit_116
private theorem topDesc_196 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, true, true] = topNode_196 := by
  rw [show ([false, false, true, true, true, false, true, true] : List Bool) = [false, false, true, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_116]
  exact checkUpperTopSplit_right topSplit_116
private theorem topDesc_197 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, false] = topNode_197 := by
  rw [show ([false, false, true, true, true, true, false, false] : List Bool) = [false, false, true, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_117]
  exact checkUpperTopSplit_left topSplit_117
private theorem topDesc_198 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, true] = topNode_198 := by
  rw [show ([false, false, true, true, true, true, false, true] : List Bool) = [false, false, true, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_117]
  exact checkUpperTopSplit_right topSplit_117
private theorem topDesc_199 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, false, true, false] = topNode_199 := by
  rw [show ([false, true, false, false, false, false, true, false] : List Bool) = [false, true, false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_120]
  exact checkUpperTopSplit_left topSplit_120
private theorem topDesc_200 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, false, true, true] = topNode_200 := by
  rw [show ([false, true, false, false, false, false, true, true] : List Bool) = [false, true, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_120]
  exact checkUpperTopSplit_right topSplit_120
private theorem topDesc_201 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, false, false] = topNode_201 := by
  rw [show ([false, true, false, false, false, true, false, false] : List Bool) = [false, true, false, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_121]
  exact checkUpperTopSplit_left topSplit_121
private theorem topDesc_202 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, false, true] = topNode_202 := by
  rw [show ([false, true, false, false, false, true, false, true] : List Bool) = [false, true, false, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_121]
  exact checkUpperTopSplit_right topSplit_121
private theorem topDesc_203 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, false, false] = topNode_203 := by
  rw [show ([false, true, false, false, true, false, false, false] : List Bool) = [false, true, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_123]
  exact checkUpperTopSplit_left topSplit_123
private theorem topDesc_204 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, false, true] = topNode_204 := by
  rw [show ([false, true, false, false, true, false, false, true] : List Bool) = [false, true, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_123]
  exact checkUpperTopSplit_right topSplit_123
private theorem topDesc_205 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, true, false] = topNode_205 := by
  rw [show ([false, true, false, false, true, false, true, false] : List Bool) = [false, true, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_124]
  exact checkUpperTopSplit_left topSplit_124
private theorem topDesc_206 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, true, true] = topNode_206 := by
  rw [show ([false, true, false, false, true, false, true, true] : List Bool) = [false, true, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_124]
  exact checkUpperTopSplit_right topSplit_124
private theorem topDesc_207 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, false, false] = topNode_207 := by
  rw [show ([false, true, false, false, true, true, false, false] : List Bool) = [false, true, false, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_125]
  exact checkUpperTopSplit_left topSplit_125
private theorem topDesc_208 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, false, true] = topNode_208 := by
  rw [show ([false, true, false, false, true, true, false, true] : List Bool) = [false, true, false, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_125]
  exact checkUpperTopSplit_right topSplit_125
private theorem topDesc_209 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, false, false] = topNode_209 := by
  rw [show ([false, true, false, true, true, true, false, false] : List Bool) = [false, true, false, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_129]
  exact checkUpperTopSplit_left topSplit_129
private theorem topDesc_210 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, false, true] = topNode_210 := by
  rw [show ([false, true, false, true, true, true, false, true] : List Bool) = [false, true, false, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_129]
  exact checkUpperTopSplit_right topSplit_129
private theorem topDesc_211 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, true, false] = topNode_211 := by
  rw [show ([false, true, false, true, true, true, true, false] : List Bool) = [false, true, false, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_130]
  exact checkUpperTopSplit_left topSplit_130
private theorem topDesc_212 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, true, true] = topNode_212 := by
  rw [show ([false, true, false, true, true, true, true, true] : List Bool) = [false, true, false, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_130]
  exact checkUpperTopSplit_right topSplit_130
private theorem topDesc_213 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, false, false] = topNode_213 := by
  rw [show ([false, true, true, false, false, false, false, false] : List Bool) = [false, true, true, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_131]
  exact checkUpperTopSplit_left topSplit_131
private theorem topDesc_214 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, false, true] = topNode_214 := by
  rw [show ([false, true, true, false, false, false, false, true] : List Bool) = [false, true, true, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_131]
  exact checkUpperTopSplit_right topSplit_131
private theorem topDesc_215 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, true, false] = topNode_215 := by
  rw [show ([false, true, true, false, false, false, true, false] : List Bool) = [false, true, true, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_132]
  exact checkUpperTopSplit_left topSplit_132
private theorem topDesc_216 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, true, true] = topNode_216 := by
  rw [show ([false, true, true, false, false, false, true, true] : List Bool) = [false, true, true, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_132]
  exact checkUpperTopSplit_right topSplit_132
private theorem topDesc_217 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, false, false] = topNode_217 := by
  rw [show ([false, true, true, false, true, true, false, false] : List Bool) = [false, true, true, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_133]
  exact checkUpperTopSplit_left topSplit_133
private theorem topDesc_218 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, false, true] = topNode_218 := by
  rw [show ([false, true, true, false, true, true, false, true] : List Bool) = [false, true, true, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_133]
  exact checkUpperTopSplit_right topSplit_133
private theorem topDesc_219 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, true, false] = topNode_219 := by
  rw [show ([false, true, true, false, true, true, true, false] : List Bool) = [false, true, true, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_134]
  exact checkUpperTopSplit_left topSplit_134
private theorem topDesc_220 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, true, true] = topNode_220 := by
  rw [show ([false, true, true, false, true, true, true, true] : List Bool) = [false, true, true, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_134]
  exact checkUpperTopSplit_right topSplit_134
private theorem topDesc_221 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, false, false] = topNode_221 := by
  rw [show ([false, true, true, true, false, false, false, false] : List Bool) = [false, true, true, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_135]
  exact checkUpperTopSplit_left topSplit_135
private theorem topDesc_222 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, false, true] = topNode_222 := by
  rw [show ([false, true, true, true, false, false, false, true] : List Bool) = [false, true, true, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_135]
  exact checkUpperTopSplit_right topSplit_135
private theorem topDesc_223 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, true, false] = topNode_223 := by
  rw [show ([false, true, true, true, false, false, true, false] : List Bool) = [false, true, true, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_136]
  exact checkUpperTopSplit_left topSplit_136
private theorem topDesc_224 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, true, true] = topNode_224 := by
  rw [show ([false, true, true, true, false, false, true, true] : List Bool) = [false, true, true, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_136]
  exact checkUpperTopSplit_right topSplit_136
private theorem topDesc_225 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, false, false] = topNode_225 := by
  rw [show ([false, true, true, true, false, true, false, false] : List Bool) = [false, true, true, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_137]
  exact checkUpperTopSplit_left topSplit_137
private theorem topDesc_226 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, false, true] = topNode_226 := by
  rw [show ([false, true, true, true, false, true, false, true] : List Bool) = [false, true, true, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_137]
  exact checkUpperTopSplit_right topSplit_137
private theorem topDesc_227 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, true, false] = topNode_227 := by
  rw [show ([false, true, true, true, false, true, true, false] : List Bool) = [false, true, true, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_138]
  exact checkUpperTopSplit_left topSplit_138
private theorem topDesc_228 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, true, true] = topNode_228 := by
  rw [show ([false, true, true, true, false, true, true, true] : List Bool) = [false, true, true, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_138]
  exact checkUpperTopSplit_right topSplit_138
private theorem topDesc_229 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, false, false, false] = topNode_229 := by
  rw [show ([false, true, true, true, true, false, false, false] : List Bool) = [false, true, true, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_139]
  exact checkUpperTopSplit_left topSplit_139
private theorem topDesc_230 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, false, false, true] = topNode_230 := by
  rw [show ([false, true, true, true, true, false, false, true] : List Bool) = [false, true, true, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_139]
  exact checkUpperTopSplit_right topSplit_139
private theorem topDesc_231 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, false, true, false] = topNode_231 := by
  rw [show ([false, true, true, true, true, false, true, false] : List Bool) = [false, true, true, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_140]
  exact checkUpperTopSplit_left topSplit_140
private theorem topDesc_232 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, false, true, true] = topNode_232 := by
  rw [show ([false, true, true, true, true, false, true, true] : List Bool) = [false, true, true, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_140]
  exact checkUpperTopSplit_right topSplit_140
private theorem topDesc_233 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, true, false, false] = topNode_233 := by
  rw [show ([false, true, true, true, true, true, false, false] : List Bool) = [false, true, true, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_141]
  exact checkUpperTopSplit_left topSplit_141
private theorem topDesc_234 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, true, true, false, true] = topNode_234 := by
  rw [show ([false, true, true, true, true, true, false, true] : List Bool) = [false, true, true, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_141]
  exact checkUpperTopSplit_right topSplit_141
private theorem topDesc_235 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, false, true, false] = topNode_235 := by
  rw [show ([true, false, false, false, false, false, true, false] : List Bool) = [true, false, false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_144]
  exact checkUpperTopSplit_left topSplit_144
private theorem topDesc_236 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, false, true, true] = topNode_236 := by
  rw [show ([true, false, false, false, false, false, true, true] : List Bool) = [true, false, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_144]
  exact checkUpperTopSplit_right topSplit_144
private theorem topDesc_237 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, true, true, false] = topNode_237 := by
  rw [show ([true, false, false, false, false, true, true, false] : List Bool) = [true, false, false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_146]
  exact checkUpperTopSplit_left topSplit_146
private theorem topDesc_238 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, true, true, true] = topNode_238 := by
  rw [show ([true, false, false, false, false, true, true, true] : List Bool) = [true, false, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_146]
  exact checkUpperTopSplit_right topSplit_146
private theorem topDesc_239 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, true, false, false, false] = topNode_239 := by
  rw [show ([true, false, false, false, true, false, false, false] : List Bool) = [true, false, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_147]
  exact checkUpperTopSplit_left topSplit_147
private theorem topDesc_240 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, true, false, false, true] = topNode_240 := by
  rw [show ([true, false, false, false, true, false, false, true] : List Bool) = [true, false, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_147]
  exact checkUpperTopSplit_right topSplit_147
private theorem topDesc_241 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, false, false, false, false] = topNode_241 := by
  rw [show ([true, false, false, true, false, false, false, false] : List Bool) = [true, false, false, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_149]
  exact checkUpperTopSplit_left topSplit_149
private theorem topDesc_242 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, false, false, false, true] = topNode_242 := by
  rw [show ([true, false, false, true, false, false, false, true] : List Bool) = [true, false, false, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_149]
  exact checkUpperTopSplit_right topSplit_149
private theorem topDesc_243 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, false, false, false] = topNode_243 := by
  rw [show ([true, false, false, true, true, false, false, false] : List Bool) = [true, false, false, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_153]
  exact checkUpperTopSplit_left topSplit_153
private theorem topDesc_244 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, false, false, true] = topNode_244 := by
  rw [show ([true, false, false, true, true, false, false, true] : List Bool) = [true, false, false, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_153]
  exact checkUpperTopSplit_right topSplit_153
private theorem topDesc_245 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, false, true, false] = topNode_245 := by
  rw [show ([true, false, false, true, true, false, true, false] : List Bool) = [true, false, false, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_154]
  exact checkUpperTopSplit_left topSplit_154
private theorem topDesc_246 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, true, true, false, true, true] = topNode_246 := by
  rw [show ([true, false, false, true, true, false, true, true] : List Bool) = [true, false, false, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_154]
  exact checkUpperTopSplit_right topSplit_154
private theorem topDesc_247 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, false, false] = topNode_247 := by
  rw [show ([false, false, false, false, false, false, false, false, false] : List Bool) = [false, false, false, false, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_157]
  exact checkUpperTopSplit_left topSplit_157
private theorem topDesc_248 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, false, true] = topNode_248 := by
  rw [show ([false, false, false, false, false, false, false, false, true] : List Bool) = [false, false, false, false, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_157]
  exact checkUpperTopSplit_right topSplit_157
private theorem topDesc_249 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, true, false] = topNode_249 := by
  rw [show ([false, false, false, false, false, false, false, true, false] : List Bool) = [false, false, false, false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_158]
  exact checkUpperTopSplit_left topSplit_158
private theorem topDesc_250 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, true, true] = topNode_250 := by
  rw [show ([false, false, false, false, false, false, false, true, true] : List Bool) = [false, false, false, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_158]
  exact checkUpperTopSplit_right topSplit_158
private theorem topDesc_251 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, false] = topNode_251 := by
  rw [show ([false, false, false, false, false, false, true, false, false] : List Bool) = [false, false, false, false, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_159]
  exact checkUpperTopSplit_left topSplit_159
private theorem topDesc_252 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true] = topNode_252 := by
  rw [show ([false, false, false, false, false, false, true, false, true] : List Bool) = [false, false, false, false, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_159]
  exact checkUpperTopSplit_right topSplit_159
private theorem topDesc_253 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false] = topNode_253 := by
  rw [show ([false, false, false, false, false, false, true, true, false] : List Bool) = [false, false, false, false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_160]
  exact checkUpperTopSplit_left topSplit_160
private theorem topDesc_254 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, true] = topNode_254 := by
  rw [show ([false, false, false, false, false, false, true, true, true] : List Bool) = [false, false, false, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_160]
  exact checkUpperTopSplit_right topSplit_160
private theorem topDesc_255 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, false] = topNode_255 := by
  rw [show ([false, false, false, false, false, true, false, false, false] : List Bool) = [false, false, false, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_161]
  exact checkUpperTopSplit_left topSplit_161
private theorem topDesc_256 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true] = topNode_256 := by
  rw [show ([false, false, false, false, false, true, false, false, true] : List Bool) = [false, false, false, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_161]
  exact checkUpperTopSplit_right topSplit_161
private theorem topDesc_257 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, true, false] = topNode_257 := by
  rw [show ([false, false, false, false, false, true, false, true, false] : List Bool) = [false, false, false, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_162]
  exact checkUpperTopSplit_left topSplit_162
private theorem topDesc_258 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, true, true] = topNode_258 := by
  rw [show ([false, false, false, false, false, true, false, true, true] : List Bool) = [false, false, false, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_162]
  exact checkUpperTopSplit_right topSplit_162
private theorem topDesc_259 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, true, false] = topNode_259 := by
  rw [show ([false, false, false, false, false, true, true, true, false] : List Bool) = [false, false, false, false, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_164]
  exact checkUpperTopSplit_left topSplit_164
private theorem topDesc_260 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, true, true] = topNode_260 := by
  rw [show ([false, false, false, false, false, true, true, true, true] : List Bool) = [false, false, false, false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_164]
  exact checkUpperTopSplit_right topSplit_164
private theorem topDesc_261 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, false, false] = topNode_261 := by
  rw [show ([false, false, false, false, true, false, false, false, false] : List Bool) = [false, false, false, false, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_165]
  exact checkUpperTopSplit_left topSplit_165
private theorem topDesc_262 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, false, true] = topNode_262 := by
  rw [show ([false, false, false, false, true, false, false, false, true] : List Bool) = [false, false, false, false, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_165]
  exact checkUpperTopSplit_right topSplit_165
private theorem topDesc_263 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, false] = topNode_263 := by
  rw [show ([false, false, false, false, true, false, false, true, false] : List Bool) = [false, false, false, false, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_166]
  exact checkUpperTopSplit_left topSplit_166
private theorem topDesc_264 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, true] = topNode_264 := by
  rw [show ([false, false, false, false, true, false, false, true, true] : List Bool) = [false, false, false, false, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_166]
  exact checkUpperTopSplit_right topSplit_166
private theorem topDesc_265 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, true, false, false] = topNode_265 := by
  rw [show ([false, false, false, false, true, false, true, false, false] : List Bool) = [false, false, false, false, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_167]
  exact checkUpperTopSplit_left topSplit_167
private theorem topDesc_266 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, true, false, true] = topNode_266 := by
  rw [show ([false, false, false, false, true, false, true, false, true] : List Bool) = [false, false, false, false, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_167]
  exact checkUpperTopSplit_right topSplit_167
private theorem topDesc_267 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, false, false] = topNode_267 := by
  rw [show ([false, false, false, false, true, true, true, false, false] : List Bool) = [false, false, false, false, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_169]
  exact checkUpperTopSplit_left topSplit_169
private theorem topDesc_268 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, false, true] = topNode_268 := by
  rw [show ([false, false, false, false, true, true, true, false, true] : List Bool) = [false, false, false, false, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_169]
  exact checkUpperTopSplit_right topSplit_169
private theorem topDesc_269 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, true, false] = topNode_269 := by
  rw [show ([false, false, false, false, true, true, true, true, false] : List Bool) = [false, false, false, false, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_170]
  exact checkUpperTopSplit_left topSplit_170
private theorem topDesc_270 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, true, true] = topNode_270 := by
  rw [show ([false, false, false, false, true, true, true, true, true] : List Bool) = [false, false, false, false, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_170]
  exact checkUpperTopSplit_right topSplit_170
private theorem topDesc_271 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, false, false] = topNode_271 := by
  rw [show ([false, false, false, true, false, false, false, false, false] : List Bool) = [false, false, false, true, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_171]
  exact checkUpperTopSplit_left topSplit_171
private theorem topDesc_272 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, false, true] = topNode_272 := by
  rw [show ([false, false, false, true, false, false, false, false, true] : List Bool) = [false, false, false, true, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_171]
  exact checkUpperTopSplit_right topSplit_171
private theorem topDesc_273 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, true, false] = topNode_273 := by
  rw [show ([false, false, false, true, false, false, false, true, false] : List Bool) = [false, false, false, true, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_172]
  exact checkUpperTopSplit_left topSplit_172
private theorem topDesc_274 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, true, true] = topNode_274 := by
  rw [show ([false, false, false, true, false, false, false, true, true] : List Bool) = [false, false, false, true, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_172]
  exact checkUpperTopSplit_right topSplit_172
private theorem topDesc_275 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, false, false] = topNode_275 := by
  rw [show ([false, false, false, true, false, false, true, false, false] : List Bool) = [false, false, false, true, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_173]
  exact checkUpperTopSplit_left topSplit_173
private theorem topDesc_276 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, false, true] = topNode_276 := by
  rw [show ([false, false, false, true, false, false, true, false, true] : List Bool) = [false, false, false, true, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_173]
  exact checkUpperTopSplit_right topSplit_173
private theorem topDesc_277 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, true, false] = topNode_277 := by
  rw [show ([false, false, false, true, false, false, true, true, false] : List Bool) = [false, false, false, true, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_174]
  exact checkUpperTopSplit_left topSplit_174
private theorem topDesc_278 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, true, true] = topNode_278 := by
  rw [show ([false, false, false, true, false, false, true, true, true] : List Bool) = [false, false, false, true, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_174]
  exact checkUpperTopSplit_right topSplit_174
private theorem topDesc_279 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, false, false] = topNode_279 := by
  rw [show ([false, false, false, true, false, true, false, false, false] : List Bool) = [false, false, false, true, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_175]
  exact checkUpperTopSplit_left topSplit_175
private theorem topDesc_280 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, false, true] = topNode_280 := by
  rw [show ([false, false, false, true, false, true, false, false, true] : List Bool) = [false, false, false, true, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_175]
  exact checkUpperTopSplit_right topSplit_175
private theorem topDesc_281 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, true, false] = topNode_281 := by
  rw [show ([false, false, false, true, false, true, false, true, false] : List Bool) = [false, false, false, true, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_176]
  exact checkUpperTopSplit_left topSplit_176
private theorem topDesc_282 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, true, true] = topNode_282 := by
  rw [show ([false, false, false, true, false, true, false, true, true] : List Bool) = [false, false, false, true, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_176]
  exact checkUpperTopSplit_right topSplit_176
private theorem topDesc_283 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, false, false] = topNode_283 := by
  rw [show ([false, false, false, true, false, true, true, false, false] : List Bool) = [false, false, false, true, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_177]
  exact checkUpperTopSplit_left topSplit_177
private theorem topDesc_284 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, false, true] = topNode_284 := by
  rw [show ([false, false, false, true, false, true, true, false, true] : List Bool) = [false, false, false, true, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_177]
  exact checkUpperTopSplit_right topSplit_177
private theorem topDesc_285 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, true, false] = topNode_285 := by
  rw [show ([false, false, false, true, false, true, true, true, false] : List Bool) = [false, false, false, true, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_178]
  exact checkUpperTopSplit_left topSplit_178
private theorem topDesc_286 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, true, true] = topNode_286 := by
  rw [show ([false, false, false, true, false, true, true, true, true] : List Bool) = [false, false, false, true, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_178]
  exact checkUpperTopSplit_right topSplit_178
private theorem topDesc_287 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, true, false, false, false, false] = topNode_287 := by
  rw [show ([false, false, false, true, true, false, false, false, false] : List Bool) = [false, false, false, true, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_179]
  exact checkUpperTopSplit_left topSplit_179
private theorem topDesc_288 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, true, false, false, false, true] = topNode_288 := by
  rw [show ([false, false, false, true, true, false, false, false, true] : List Bool) = [false, false, false, true, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_179]
  exact checkUpperTopSplit_right topSplit_179
private theorem topDesc_289 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, false, true, false] = topNode_289 := by
  rw [show ([false, false, true, false, true, false, false, true, false] : List Bool) = [false, false, true, false, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_182]
  exact checkUpperTopSplit_left topSplit_182
private theorem topDesc_290 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, false, true, true] = topNode_290 := by
  rw [show ([false, false, true, false, true, false, false, true, true] : List Bool) = [false, false, true, false, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_182]
  exact checkUpperTopSplit_right topSplit_182
private theorem topDesc_291 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, true, false, false] = topNode_291 := by
  rw [show ([false, false, true, false, true, false, true, false, false] : List Bool) = [false, false, true, false, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_183]
  exact checkUpperTopSplit_left topSplit_183
private theorem topDesc_292 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, true, false, true] = topNode_292 := by
  rw [show ([false, false, true, false, true, false, true, false, true] : List Bool) = [false, false, true, false, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_183]
  exact checkUpperTopSplit_right topSplit_183
private theorem topDesc_293 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, true, true, false] = topNode_293 := by
  rw [show ([false, false, true, false, true, false, true, true, false] : List Bool) = [false, false, true, false, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_184]
  exact checkUpperTopSplit_left topSplit_184
private theorem topDesc_294 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, true, true, true] = topNode_294 := by
  rw [show ([false, false, true, false, true, false, true, true, true] : List Bool) = [false, false, true, false, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_184]
  exact checkUpperTopSplit_right topSplit_184
private theorem topDesc_295 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, false, false, false] = topNode_295 := by
  rw [show ([false, false, true, false, true, true, false, false, false] : List Bool) = [false, false, true, false, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_185]
  exact checkUpperTopSplit_left topSplit_185
private theorem topDesc_296 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, false, false, true] = topNode_296 := by
  rw [show ([false, false, true, false, true, true, false, false, true] : List Bool) = [false, false, true, false, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_185]
  exact checkUpperTopSplit_right topSplit_185
private theorem topDesc_297 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, false, true, false] = topNode_297 := by
  rw [show ([false, false, true, false, true, true, false, true, false] : List Bool) = [false, false, true, false, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_186]
  exact checkUpperTopSplit_left topSplit_186
private theorem topDesc_298 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, false, true, true] = topNode_298 := by
  rw [show ([false, false, true, false, true, true, false, true, true] : List Bool) = [false, false, true, false, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_186]
  exact checkUpperTopSplit_right topSplit_186
private theorem topDesc_299 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, true, false, false] = topNode_299 := by
  rw [show ([false, false, true, false, true, true, true, false, false] : List Bool) = [false, false, true, false, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_187]
  exact checkUpperTopSplit_left topSplit_187
private theorem topDesc_300 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, true, false, true] = topNode_300 := by
  rw [show ([false, false, true, false, true, true, true, false, true] : List Bool) = [false, false, true, false, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_187]
  exact checkUpperTopSplit_right topSplit_187
private theorem topDesc_301 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, true, true, false] = topNode_301 := by
  rw [show ([false, false, true, false, true, true, true, true, false] : List Bool) = [false, false, true, false, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_188]
  exact checkUpperTopSplit_left topSplit_188
private theorem topDesc_302 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, true, true, true] = topNode_302 := by
  rw [show ([false, false, true, false, true, true, true, true, true] : List Bool) = [false, false, true, false, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_188]
  exact checkUpperTopSplit_right topSplit_188
private theorem topDesc_303 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, false, false] = topNode_303 := by
  rw [show ([false, false, true, true, false, true, false, false, false] : List Bool) = [false, false, true, true, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_189]
  exact checkUpperTopSplit_left topSplit_189
private theorem topDesc_304 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, false, true] = topNode_304 := by
  rw [show ([false, false, true, true, false, true, false, false, true] : List Bool) = [false, false, true, true, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_189]
  exact checkUpperTopSplit_right topSplit_189
private theorem topDesc_305 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, true, false] = topNode_305 := by
  rw [show ([false, false, true, true, false, true, false, true, false] : List Bool) = [false, false, true, true, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_190]
  exact checkUpperTopSplit_left topSplit_190
private theorem topDesc_306 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, true, true] = topNode_306 := by
  rw [show ([false, false, true, true, false, true, false, true, true] : List Bool) = [false, false, true, true, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_190]
  exact checkUpperTopSplit_right topSplit_190
private theorem topDesc_307 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, true, false, false] = topNode_307 := by
  rw [show ([false, false, true, true, false, true, true, false, false] : List Bool) = [false, false, true, true, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_191]
  exact checkUpperTopSplit_left topSplit_191
private theorem topDesc_308 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, true, false, true] = topNode_308 := by
  rw [show ([false, false, true, true, false, true, true, false, true] : List Bool) = [false, false, true, true, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_191]
  exact checkUpperTopSplit_right topSplit_191
private theorem topDesc_309 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, true, true, false] = topNode_309 := by
  rw [show ([false, false, true, true, false, true, true, true, false] : List Bool) = [false, false, true, true, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_192]
  exact checkUpperTopSplit_left topSplit_192
private theorem topDesc_310 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, true, true, true] = topNode_310 := by
  rw [show ([false, false, true, true, false, true, true, true, true] : List Bool) = [false, false, true, true, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_192]
  exact checkUpperTopSplit_right topSplit_192
private theorem topDesc_311 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, false, false, false] = topNode_311 := by
  rw [show ([false, false, true, true, true, false, false, false, false] : List Bool) = [false, false, true, true, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_193]
  exact checkUpperTopSplit_left topSplit_193
private theorem topDesc_312 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, false, false, true] = topNode_312 := by
  rw [show ([false, false, true, true, true, false, false, false, true] : List Bool) = [false, false, true, true, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_193]
  exact checkUpperTopSplit_right topSplit_193
private theorem topDesc_313 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, false, true, false] = topNode_313 := by
  rw [show ([false, false, true, true, true, false, false, true, false] : List Bool) = [false, false, true, true, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_194]
  exact checkUpperTopSplit_left topSplit_194
private theorem topDesc_314 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, false, false, true, true] = topNode_314 := by
  rw [show ([false, false, true, true, true, false, false, true, true] : List Bool) = [false, false, true, true, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_194]
  exact checkUpperTopSplit_right topSplit_194
private theorem topDesc_315 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, false, false] = topNode_315 := by
  rw [show ([false, false, true, true, true, true, false, false, false] : List Bool) = [false, false, true, true, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_197]
  exact checkUpperTopSplit_left topSplit_197
private theorem topDesc_316 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, false, true] = topNode_316 := by
  rw [show ([false, false, true, true, true, true, false, false, true] : List Bool) = [false, false, true, true, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_197]
  exact checkUpperTopSplit_right topSplit_197
private theorem topDesc_317 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, true, false] = topNode_317 := by
  rw [show ([false, false, true, true, true, true, false, true, false] : List Bool) = [false, false, true, true, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_198]
  exact checkUpperTopSplit_left topSplit_198
private theorem topDesc_318 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, true, true] = topNode_318 := by
  rw [show ([false, false, true, true, true, true, false, true, true] : List Bool) = [false, false, true, true, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_198]
  exact checkUpperTopSplit_right topSplit_198
private theorem topDesc_319 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, false, true, true, false] = topNode_319 := by
  rw [show ([false, true, false, false, false, false, true, true, false] : List Bool) = [false, true, false, false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_200]
  exact checkUpperTopSplit_left topSplit_200
private theorem topDesc_320 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, false, true, true, true] = topNode_320 := by
  rw [show ([false, true, false, false, false, false, true, true, true] : List Bool) = [false, true, false, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_200]
  exact checkUpperTopSplit_right topSplit_200
private theorem topDesc_321 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, false, false, false] = topNode_321 := by
  rw [show ([false, true, false, false, false, true, false, false, false] : List Bool) = [false, true, false, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_201]
  exact checkUpperTopSplit_left topSplit_201
private theorem topDesc_322 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, false, false, true] = topNode_322 := by
  rw [show ([false, true, false, false, false, true, false, false, true] : List Bool) = [false, true, false, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_201]
  exact checkUpperTopSplit_right topSplit_201
private theorem topDesc_323 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, false, true, false] = topNode_323 := by
  rw [show ([false, true, false, false, false, true, false, true, false] : List Bool) = [false, true, false, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_202]
  exact checkUpperTopSplit_left topSplit_202
private theorem topDesc_324 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, false, true, true] = topNode_324 := by
  rw [show ([false, true, false, false, false, true, false, true, true] : List Bool) = [false, true, false, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_202]
  exact checkUpperTopSplit_right topSplit_202
private theorem topDesc_325 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, false, false, false] = topNode_325 := by
  rw [show ([false, true, false, false, true, false, false, false, false] : List Bool) = [false, true, false, false, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_203]
  exact checkUpperTopSplit_left topSplit_203
private theorem topDesc_326 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, false, false, true] = topNode_326 := by
  rw [show ([false, true, false, false, true, false, false, false, true] : List Bool) = [false, true, false, false, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_203]
  exact checkUpperTopSplit_right topSplit_203
private theorem topDesc_327 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, true, false, false] = topNode_327 := by
  rw [show ([false, true, false, false, true, false, true, false, false] : List Bool) = [false, true, false, false, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_205]
  exact checkUpperTopSplit_left topSplit_205
private theorem topDesc_328 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, true, false, true] = topNode_328 := by
  rw [show ([false, true, false, false, true, false, true, false, true] : List Bool) = [false, true, false, false, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_205]
  exact checkUpperTopSplit_right topSplit_205
private theorem topDesc_329 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, true, true, false] = topNode_329 := by
  rw [show ([false, true, false, false, true, false, true, true, false] : List Bool) = [false, true, false, false, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_206]
  exact checkUpperTopSplit_left topSplit_206
private theorem topDesc_330 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, true, true, true] = topNode_330 := by
  rw [show ([false, true, false, false, true, false, true, true, true] : List Bool) = [false, true, false, false, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_206]
  exact checkUpperTopSplit_right topSplit_206
private theorem topDesc_331 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, false, false, false] = topNode_331 := by
  rw [show ([false, true, false, false, true, true, false, false, false] : List Bool) = [false, true, false, false, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_207]
  exact checkUpperTopSplit_left topSplit_207
private theorem topDesc_332 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, false, false, true] = topNode_332 := by
  rw [show ([false, true, false, false, true, true, false, false, true] : List Bool) = [false, true, false, false, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_207]
  exact checkUpperTopSplit_right topSplit_207
private theorem topDesc_333 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, false, true, false] = topNode_333 := by
  rw [show ([false, true, false, false, true, true, false, true, false] : List Bool) = [false, true, false, false, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_208]
  exact checkUpperTopSplit_left topSplit_208
private theorem topDesc_334 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, false, true, true] = topNode_334 := by
  rw [show ([false, true, false, false, true, true, false, true, true] : List Bool) = [false, true, false, false, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_208]
  exact checkUpperTopSplit_right topSplit_208
private theorem topDesc_335 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, false, false, false] = topNode_335 := by
  rw [show ([false, true, false, true, true, true, false, false, false] : List Bool) = [false, true, false, true, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_209]
  exact checkUpperTopSplit_left topSplit_209
private theorem topDesc_336 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, false, false, true] = topNode_336 := by
  rw [show ([false, true, false, true, true, true, false, false, true] : List Bool) = [false, true, false, true, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_209]
  exact checkUpperTopSplit_right topSplit_209
private theorem topDesc_337 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, true, false, false] = topNode_337 := by
  rw [show ([false, true, false, true, true, true, true, false, false] : List Bool) = [false, true, false, true, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_211]
  exact checkUpperTopSplit_left topSplit_211
private theorem topDesc_338 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, true, true, true, true, false, true] = topNode_338 := by
  rw [show ([false, true, false, true, true, true, true, false, true] : List Bool) = [false, true, false, true, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_211]
  exact checkUpperTopSplit_right topSplit_211
private theorem topDesc_339 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, false, false, false] = topNode_339 := by
  rw [show ([false, true, true, false, false, false, false, false, false] : List Bool) = [false, true, true, false, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_213]
  exact checkUpperTopSplit_left topSplit_213
private theorem topDesc_340 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, false, false, true] = topNode_340 := by
  rw [show ([false, true, true, false, false, false, false, false, true] : List Bool) = [false, true, true, false, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_213]
  exact checkUpperTopSplit_right topSplit_213
private theorem topDesc_341 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, false, true, false] = topNode_341 := by
  rw [show ([false, true, true, false, false, false, false, true, false] : List Bool) = [false, true, true, false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_214]
  exact checkUpperTopSplit_left topSplit_214
private theorem topDesc_342 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, false, false, false, true, true] = topNode_342 := by
  rw [show ([false, true, true, false, false, false, false, true, true] : List Bool) = [false, true, true, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_214]
  exact checkUpperTopSplit_right topSplit_214
private theorem topDesc_343 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, false, true, false] = topNode_343 := by
  rw [show ([false, true, true, false, true, true, false, true, false] : List Bool) = [false, true, true, false, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_218]
  exact checkUpperTopSplit_left topSplit_218
private theorem topDesc_344 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, false, true, true] = topNode_344 := by
  rw [show ([false, true, true, false, true, true, false, true, true] : List Bool) = [false, true, true, false, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_218]
  exact checkUpperTopSplit_right topSplit_218
private theorem topDesc_345 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, true, false, false] = topNode_345 := by
  rw [show ([false, true, true, false, true, true, true, false, false] : List Bool) = [false, true, true, false, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_219]
  exact checkUpperTopSplit_left topSplit_219
private theorem topDesc_346 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, true, false, true] = topNode_346 := by
  rw [show ([false, true, true, false, true, true, true, false, true] : List Bool) = [false, true, true, false, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_219]
  exact checkUpperTopSplit_right topSplit_219
private theorem topDesc_347 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, true, true, false] = topNode_347 := by
  rw [show ([false, true, true, false, true, true, true, true, false] : List Bool) = [false, true, true, false, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_220]
  exact checkUpperTopSplit_left topSplit_220
private theorem topDesc_348 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, false, true, true, true, true, true] = topNode_348 := by
  rw [show ([false, true, true, false, true, true, true, true, true] : List Bool) = [false, true, true, false, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_220]
  exact checkUpperTopSplit_right topSplit_220
private theorem topDesc_349 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, false, true, false] = topNode_349 := by
  rw [show ([false, true, true, true, false, false, false, true, false] : List Bool) = [false, true, true, true, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_222]
  exact checkUpperTopSplit_left topSplit_222
private theorem topDesc_350 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, false, true, true] = topNode_350 := by
  rw [show ([false, true, true, true, false, false, false, true, true] : List Bool) = [false, true, true, true, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_222]
  exact checkUpperTopSplit_right topSplit_222
private theorem topDesc_351 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, true, false, false] = topNode_351 := by
  rw [show ([false, true, true, true, false, false, true, false, false] : List Bool) = [false, true, true, true, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_223]
  exact checkUpperTopSplit_left topSplit_223
private theorem topDesc_352 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, true, false, true] = topNode_352 := by
  rw [show ([false, true, true, true, false, false, true, false, true] : List Bool) = [false, true, true, true, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_223]
  exact checkUpperTopSplit_right topSplit_223
private theorem topDesc_353 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, true, true, false] = topNode_353 := by
  rw [show ([false, true, true, true, false, false, true, true, false] : List Bool) = [false, true, true, true, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_224]
  exact checkUpperTopSplit_left topSplit_224
private theorem topDesc_354 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, false, true, true, true] = topNode_354 := by
  rw [show ([false, true, true, true, false, false, true, true, true] : List Bool) = [false, true, true, true, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_224]
  exact checkUpperTopSplit_right topSplit_224
private theorem topDesc_355 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, false, false, false] = topNode_355 := by
  rw [show ([false, true, true, true, false, true, false, false, false] : List Bool) = [false, true, true, true, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_225]
  exact checkUpperTopSplit_left topSplit_225
private theorem topDesc_356 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, false, false, true] = topNode_356 := by
  rw [show ([false, true, true, true, false, true, false, false, true] : List Bool) = [false, true, true, true, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_225]
  exact checkUpperTopSplit_right topSplit_225
private theorem topDesc_357 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, true, false, false] = topNode_357 := by
  rw [show ([false, true, true, true, false, true, true, false, false] : List Bool) = [false, true, true, true, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_227]
  exact checkUpperTopSplit_left topSplit_227
private theorem topDesc_358 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, true, true, false, true, true, false, true] = topNode_358 := by
  rw [show ([false, true, true, true, false, true, true, false, true] : List Bool) = [false, true, true, true, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_227]
  exact checkUpperTopSplit_right topSplit_227
private theorem topDesc_359 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, false, true, false, false] = topNode_359 := by
  rw [show ([true, false, false, false, false, false, true, false, false] : List Bool) = [true, false, false, false, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_235]
  exact checkUpperTopSplit_left topSplit_235
private theorem topDesc_360 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, false, true, false, true] = topNode_360 := by
  rw [show ([true, false, false, false, false, false, true, false, true] : List Bool) = [true, false, false, false, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_235]
  exact checkUpperTopSplit_right topSplit_235
private theorem topDesc_361 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, false, true, true, false] = topNode_361 := by
  rw [show ([true, false, false, false, false, false, true, true, false] : List Bool) = [true, false, false, false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_236]
  exact checkUpperTopSplit_left topSplit_236
private theorem topDesc_362 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, false, true, true, true] = topNode_362 := by
  rw [show ([true, false, false, false, false, false, true, true, true] : List Bool) = [true, false, false, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_236]
  exact checkUpperTopSplit_right topSplit_236
private theorem topDesc_363 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, true, true, false, false] = topNode_363 := by
  rw [show ([true, false, false, false, false, true, true, false, false] : List Bool) = [true, false, false, false, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_237]
  exact checkUpperTopSplit_left topSplit_237
private theorem topDesc_364 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [true, false, false, false, false, true, true, false, true] = topNode_364 := by
  rw [show ([true, false, false, false, false, true, true, false, true] : List Bool) = [true, false, false, false, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_237]
  exact checkUpperTopSplit_right topSplit_237
private theorem topDesc_365 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, false, false, true] = topNode_365 := by
  rw [show ([false, false, false, false, false, false, false, false, false, true] : List Bool) = [false, false, false, false, false, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_247]
  exact checkUpperTopStep_eq topStep_247
private theorem topDesc_366 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, true, true, false] = topNode_366 := by
  rw [show ([false, false, false, false, false, false, false, true, true, false] : List Bool) = [false, false, false, false, false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_250]
  exact checkUpperTopSplit_left topSplit_250
private theorem topDesc_367 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, true, true, true] = topNode_367 := by
  rw [show ([false, false, false, false, false, false, false, true, true, true] : List Bool) = [false, false, false, false, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_250]
  exact checkUpperTopSplit_right topSplit_250
private theorem topDesc_368 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, false, false] = topNode_368 := by
  rw [show ([false, false, false, false, false, false, true, false, false, false] : List Bool) = [false, false, false, false, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_251]
  exact checkUpperTopSplit_left topSplit_251
private theorem topDesc_369 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, false, true] = topNode_369 := by
  rw [show ([false, false, false, false, false, false, true, false, false, true] : List Bool) = [false, false, false, false, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_251]
  exact checkUpperTopSplit_right topSplit_251
private theorem topDesc_370 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, false] = topNode_370 := by
  rw [show ([false, false, false, false, false, false, true, false, true, false] : List Bool) = [false, false, false, false, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_252]
  exact checkUpperTopSplit_left topSplit_252
private theorem topDesc_371 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, true] = topNode_371 := by
  rw [show ([false, false, false, false, false, false, true, false, true, true] : List Bool) = [false, false, false, false, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_252]
  exact checkUpperTopSplit_right topSplit_252
private theorem topDesc_372 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, false] = topNode_372 := by
  rw [show ([false, false, false, false, false, false, true, true, false, false] : List Bool) = [false, false, false, false, false, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_253]
  exact checkUpperTopSplit_left topSplit_253
private theorem topDesc_373 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, true] = topNode_373 := by
  rw [show ([false, false, false, false, false, false, true, true, false, true] : List Bool) = [false, false, false, false, false, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_253]
  exact checkUpperTopSplit_right topSplit_253
private theorem topDesc_374 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, true, false] = topNode_374 := by
  rw [show ([false, false, false, false, false, false, true, true, true, false] : List Bool) = [false, false, false, false, false, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_254]
  exact checkUpperTopSplit_left topSplit_254
private theorem topDesc_375 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, true, true] = topNode_375 := by
  rw [show ([false, false, false, false, false, false, true, true, true, true] : List Bool) = [false, false, false, false, false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_254]
  exact checkUpperTopSplit_right topSplit_254
private theorem topDesc_376 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, false, false] = topNode_376 := by
  rw [show ([false, false, false, false, false, true, false, false, false, false] : List Bool) = [false, false, false, false, false, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_255]
  exact checkUpperTopSplit_left topSplit_255
private theorem topDesc_377 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, false, true] = topNode_377 := by
  rw [show ([false, false, false, false, false, true, false, false, false, true] : List Bool) = [false, false, false, false, false, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_255]
  exact checkUpperTopSplit_right topSplit_255
private theorem topDesc_378 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, false] = topNode_378 := by
  rw [show ([false, false, false, false, false, true, false, false, true, false] : List Bool) = [false, false, false, false, false, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_256]
  exact checkUpperTopSplit_left topSplit_256
private theorem topDesc_379 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, true] = topNode_379 := by
  rw [show ([false, false, false, false, false, true, false, false, true, true] : List Bool) = [false, false, false, false, false, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_256]
  exact checkUpperTopSplit_right topSplit_256
private theorem topDesc_380 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, true, false, false] = topNode_380 := by
  rw [show ([false, false, false, false, false, true, false, true, false, false] : List Bool) = [false, false, false, false, false, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_257]
  exact checkUpperTopSplit_left topSplit_257
private theorem topDesc_381 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, true, false, true] = topNode_381 := by
  rw [show ([false, false, false, false, false, true, false, true, false, true] : List Bool) = [false, false, false, false, false, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_257]
  exact checkUpperTopSplit_right topSplit_257
private theorem topDesc_382 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, true, true, false] = topNode_382 := by
  rw [show ([false, false, false, false, false, true, true, true, true, false] : List Bool) = [false, false, false, false, false, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_260]
  exact checkUpperTopSplit_left topSplit_260
private theorem topDesc_383 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, true, true, true] = topNode_383 := by
  rw [show ([false, false, false, false, false, true, true, true, true, true] : List Bool) = [false, false, false, false, false, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_260]
  exact checkUpperTopSplit_right topSplit_260
private theorem topDesc_384 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, false, false, false] = topNode_384 := by
  rw [show ([false, false, false, false, true, false, false, false, false, false] : List Bool) = [false, false, false, false, true, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_261]
  exact checkUpperTopSplit_left topSplit_261
private theorem topDesc_385 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, false, false, true] = topNode_385 := by
  rw [show ([false, false, false, false, true, false, false, false, false, true] : List Bool) = [false, false, false, false, true, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_261]
  exact checkUpperTopSplit_right topSplit_261
private theorem topDesc_386 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, false, false] = topNode_386 := by
  rw [show ([false, false, false, false, true, false, false, true, false, false] : List Bool) = [false, false, false, false, true, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_263]
  exact checkUpperTopSplit_left topSplit_263
private theorem topDesc_387 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, false, true] = topNode_387 := by
  rw [show ([false, false, false, false, true, false, false, true, false, true] : List Bool) = [false, false, false, false, true, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_263]
  exact checkUpperTopSplit_right topSplit_263
private theorem topDesc_388 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, true, false] = topNode_388 := by
  rw [show ([false, false, false, false, true, false, false, true, true, false] : List Bool) = [false, false, false, false, true, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_264]
  exact checkUpperTopSplit_left topSplit_264
private theorem topDesc_389 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, true, true] = topNode_389 := by
  rw [show ([false, false, false, false, true, false, false, true, true, true] : List Bool) = [false, false, false, false, true, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_264]
  exact checkUpperTopSplit_right topSplit_264
private theorem topDesc_390 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, true, false, false, false] = topNode_390 := by
  rw [show ([false, false, false, false, true, false, true, false, false, false] : List Bool) = [false, false, false, false, true, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_265]
  exact checkUpperTopSplit_left topSplit_265
private theorem topDesc_391 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, true, false, false, true] = topNode_391 := by
  rw [show ([false, false, false, false, true, false, true, false, false, true] : List Bool) = [false, false, false, false, true, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_265]
  exact checkUpperTopSplit_right topSplit_265
private theorem topDesc_392 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, true, false, false] = topNode_392 := by
  rw [show ([false, false, false, false, true, true, true, true, false, false] : List Bool) = [false, false, false, false, true, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_269]
  exact checkUpperTopSplit_left topSplit_269
private theorem topDesc_393 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, true, false, true] = topNode_393 := by
  rw [show ([false, false, false, false, true, true, true, true, false, true] : List Bool) = [false, false, false, false, true, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_269]
  exact checkUpperTopSplit_right topSplit_269
private theorem topDesc_394 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, true, true, false] = topNode_394 := by
  rw [show ([false, false, false, false, true, true, true, true, true, false] : List Bool) = [false, false, false, false, true, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_270]
  exact checkUpperTopSplit_left topSplit_270
private theorem topDesc_395 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, true, true, true] = topNode_395 := by
  rw [show ([false, false, false, false, true, true, true, true, true, true] : List Bool) = [false, false, false, false, true, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_270]
  exact checkUpperTopSplit_right topSplit_270
private theorem topDesc_396 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, false, false, false] = topNode_396 := by
  rw [show ([false, false, false, true, false, false, false, false, false, false] : List Bool) = [false, false, false, true, false, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_271]
  exact checkUpperTopSplit_left topSplit_271
private theorem topDesc_397 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, false, false, true] = topNode_397 := by
  rw [show ([false, false, false, true, false, false, false, false, false, true] : List Bool) = [false, false, false, true, false, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_271]
  exact checkUpperTopSplit_right topSplit_271
private theorem topDesc_398 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, false, true, false] = topNode_398 := by
  rw [show ([false, false, false, true, false, false, false, false, true, false] : List Bool) = [false, false, false, true, false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_272]
  exact checkUpperTopSplit_left topSplit_272
private theorem topDesc_399 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, false, true, true] = topNode_399 := by
  rw [show ([false, false, false, true, false, false, false, false, true, true] : List Bool) = [false, false, false, true, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_272]
  exact checkUpperTopSplit_right topSplit_272
private theorem topDesc_400 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, true, true, false] = topNode_400 := by
  rw [show ([false, false, false, true, false, false, false, true, true, false] : List Bool) = [false, false, false, true, false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_274]
  exact checkUpperTopSplit_left topSplit_274
private theorem topDesc_401 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, true, true, true] = topNode_401 := by
  rw [show ([false, false, false, true, false, false, false, true, true, true] : List Bool) = [false, false, false, true, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_274]
  exact checkUpperTopSplit_right topSplit_274
private theorem topDesc_402 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, false, false, false] = topNode_402 := by
  rw [show ([false, false, false, true, false, false, true, false, false, false] : List Bool) = [false, false, false, true, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_275]
  exact checkUpperTopSplit_left topSplit_275
private theorem topDesc_403 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, false, false, true] = topNode_403 := by
  rw [show ([false, false, false, true, false, false, true, false, false, true] : List Bool) = [false, false, false, true, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_275]
  exact checkUpperTopSplit_right topSplit_275
private theorem topDesc_404 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, false, true, false] = topNode_404 := by
  rw [show ([false, false, false, true, false, false, true, false, true, false] : List Bool) = [false, false, false, true, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_276]
  exact checkUpperTopSplit_left topSplit_276
private theorem topDesc_405 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, false, true, true] = topNode_405 := by
  rw [show ([false, false, false, true, false, false, true, false, true, true] : List Bool) = [false, false, false, true, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_276]
  exact checkUpperTopSplit_right topSplit_276
private theorem topDesc_406 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, true, false, false] = topNode_406 := by
  rw [show ([false, false, false, true, false, false, true, true, false, false] : List Bool) = [false, false, false, true, false, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_277]
  exact checkUpperTopSplit_left topSplit_277
private theorem topDesc_407 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, true, false, true] = topNode_407 := by
  rw [show ([false, false, false, true, false, false, true, true, false, true] : List Bool) = [false, false, false, true, false, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_277]
  exact checkUpperTopSplit_right topSplit_277
private theorem topDesc_408 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, true, true, false] = topNode_408 := by
  rw [show ([false, false, false, true, false, false, true, true, true, false] : List Bool) = [false, false, false, true, false, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_278]
  exact checkUpperTopSplit_left topSplit_278
private theorem topDesc_409 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, true, true, true] = topNode_409 := by
  rw [show ([false, false, false, true, false, false, true, true, true, true] : List Bool) = [false, false, false, true, false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_278]
  exact checkUpperTopSplit_right topSplit_278
private theorem topDesc_410 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, false, false, false] = topNode_410 := by
  rw [show ([false, false, false, true, false, true, false, false, false, false] : List Bool) = [false, false, false, true, false, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_279]
  exact checkUpperTopSplit_left topSplit_279
private theorem topDesc_411 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, false, false, true] = topNode_411 := by
  rw [show ([false, false, false, true, false, true, false, false, false, true] : List Bool) = [false, false, false, true, false, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_279]
  exact checkUpperTopSplit_right topSplit_279
private theorem topDesc_412 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, false, true, false] = topNode_412 := by
  rw [show ([false, false, false, true, false, true, false, false, true, false] : List Bool) = [false, false, false, true, false, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_280]
  exact checkUpperTopSplit_left topSplit_280
private theorem topDesc_413 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, false, true, true] = topNode_413 := by
  rw [show ([false, false, false, true, false, true, false, false, true, true] : List Bool) = [false, false, false, true, false, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_280]
  exact checkUpperTopSplit_right topSplit_280
private theorem topDesc_414 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, true, true, false] = topNode_414 := by
  rw [show ([false, false, false, true, false, true, false, true, true, false] : List Bool) = [false, false, false, true, false, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_282]
  exact checkUpperTopSplit_left topSplit_282
private theorem topDesc_415 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, false, true, true, true] = topNode_415 := by
  rw [show ([false, false, false, true, false, true, false, true, true, true] : List Bool) = [false, false, false, true, false, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_282]
  exact checkUpperTopSplit_right topSplit_282
private theorem topDesc_416 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, false, false, false] = topNode_416 := by
  rw [show ([false, false, false, true, false, true, true, false, false, false] : List Bool) = [false, false, false, true, false, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_283]
  exact checkUpperTopSplit_left topSplit_283
private theorem topDesc_417 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, false, false, true] = topNode_417 := by
  rw [show ([false, false, false, true, false, true, true, false, false, true] : List Bool) = [false, false, false, true, false, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_283]
  exact checkUpperTopSplit_right topSplit_283
private theorem topDesc_418 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, false, true, false] = topNode_418 := by
  rw [show ([false, false, false, true, false, true, true, false, true, false] : List Bool) = [false, false, false, true, false, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_284]
  exact checkUpperTopSplit_left topSplit_284
private theorem topDesc_419 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, false, true, true] = topNode_419 := by
  rw [show ([false, false, false, true, false, true, true, false, true, true] : List Bool) = [false, false, false, true, false, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_284]
  exact checkUpperTopSplit_right topSplit_284
private theorem topDesc_420 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, true, false, false] = topNode_420 := by
  rw [show ([false, false, false, true, false, true, true, true, false, false] : List Bool) = [false, false, false, true, false, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_285]
  exact checkUpperTopSplit_left topSplit_285
private theorem topDesc_421 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, true, false, true] = topNode_421 := by
  rw [show ([false, false, false, true, false, true, true, true, false, true] : List Bool) = [false, false, false, true, false, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_285]
  exact checkUpperTopSplit_right topSplit_285
private theorem topDesc_422 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, false, true, false, false] = topNode_422 := by
  rw [show ([false, false, true, false, true, false, false, true, false, false] : List Bool) = [false, false, true, false, true, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_289]
  exact checkUpperTopSplit_left topSplit_289
private theorem topDesc_423 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, false, true, false, true] = topNode_423 := by
  rw [show ([false, false, true, false, true, false, false, true, false, true] : List Bool) = [false, false, true, false, true, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_289]
  exact checkUpperTopSplit_right topSplit_289
private theorem topDesc_424 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, true, false, true, false] = topNode_424 := by
  rw [show ([false, false, true, false, true, false, true, false, true, false] : List Bool) = [false, false, true, false, true, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_292]
  exact checkUpperTopSplit_left topSplit_292
private theorem topDesc_425 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, false, true, false, true, true] = topNode_425 := by
  rw [show ([false, false, true, false, true, false, true, false, true, true] : List Bool) = [false, false, true, false, true, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_292]
  exact checkUpperTopSplit_right topSplit_292
private theorem topDesc_426 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, false, false, false, false] = topNode_426 := by
  rw [show ([false, false, true, false, true, true, false, false, false, false] : List Bool) = [false, false, true, false, true, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_295]
  exact checkUpperTopSplit_left topSplit_295
private theorem topDesc_427 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, false, false, false, true] = topNode_427 := by
  rw [show ([false, false, true, false, true, true, false, false, false, true] : List Bool) = [false, false, true, false, true, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_295]
  exact checkUpperTopSplit_right topSplit_295
private theorem topDesc_428 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, true, false, false, false] = topNode_428 := by
  rw [show ([false, false, true, false, true, true, true, false, false, false] : List Bool) = [false, false, true, false, true, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_299]
  exact checkUpperTopSplit_left topSplit_299
private theorem topDesc_429 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, false, true, true, true, false, false, true] = topNode_429 := by
  rw [show ([false, false, true, false, true, true, true, false, false, true] : List Bool) = [false, false, true, false, true, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_299]
  exact checkUpperTopSplit_right topSplit_299
private theorem topDesc_430 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, false, true, false] = topNode_430 := by
  rw [show ([false, false, true, true, false, true, false, false, true, false] : List Bool) = [false, false, true, true, false, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_304]
  exact checkUpperTopSplit_left topSplit_304
private theorem topDesc_431 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, false, true, true] = topNode_431 := by
  rw [show ([false, false, true, true, false, true, false, false, true, true] : List Bool) = [false, false, true, true, false, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_304]
  exact checkUpperTopSplit_right topSplit_304
private theorem topDesc_432 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, true, false, false] = topNode_432 := by
  rw [show ([false, false, true, true, false, true, false, true, false, false] : List Bool) = [false, false, true, true, false, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_305]
  exact checkUpperTopSplit_left topSplit_305
private theorem topDesc_433 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, true, false, true] = topNode_433 := by
  rw [show ([false, false, true, true, false, true, false, true, false, true] : List Bool) = [false, false, true, true, false, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_305]
  exact checkUpperTopSplit_right topSplit_305
private theorem topDesc_434 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, true, true, false] = topNode_434 := by
  rw [show ([false, false, true, true, false, true, false, true, true, false] : List Bool) = [false, false, true, true, false, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_306]
  exact checkUpperTopSplit_left topSplit_306
private theorem topDesc_435 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, false, true, false, true, true, true] = topNode_435 := by
  rw [show ([false, false, true, true, false, true, false, true, true, true] : List Bool) = [false, false, true, true, false, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_306]
  exact checkUpperTopSplit_right topSplit_306
private theorem topDesc_436 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, false, true, false] = topNode_436 := by
  rw [show ([false, false, true, true, true, true, false, false, true, false] : List Bool) = [false, false, true, true, true, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_316]
  exact checkUpperTopSplit_left topSplit_316
private theorem topDesc_437 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, false, true, true] = topNode_437 := by
  rw [show ([false, false, true, true, true, true, false, false, true, true] : List Bool) = [false, false, true, true, true, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_316]
  exact checkUpperTopSplit_right topSplit_316
private theorem topDesc_438 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, true, true, false] = topNode_438 := by
  rw [show ([false, false, true, true, true, true, false, true, true, false] : List Bool) = [false, false, true, true, true, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_318]
  exact checkUpperTopSplit_left topSplit_318
private theorem topDesc_439 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, true, true, true, true, false, true, true, true] = topNode_439 := by
  rw [show ([false, false, true, true, true, true, false, true, true, true] : List Bool) = [false, false, true, true, true, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_318]
  exact checkUpperTopSplit_right topSplit_318
private theorem topDesc_440 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, false, false, false, false] = topNode_440 := by
  rw [show ([false, true, false, false, false, true, false, false, false, false] : List Bool) = [false, true, false, false, false, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_321]
  exact checkUpperTopSplit_left topSplit_321
private theorem topDesc_441 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, false, true, false, false, false, true] = topNode_441 := by
  rw [show ([false, true, false, false, false, true, false, false, false, true] : List Bool) = [false, true, false, false, false, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_321]
  exact checkUpperTopSplit_right topSplit_321
private theorem topDesc_442 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, true, false, true, false] = topNode_442 := by
  rw [show ([false, true, false, false, true, false, true, false, true, false] : List Bool) = [false, true, false, false, true, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_328]
  exact checkUpperTopSplit_left topSplit_328
private theorem topDesc_443 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, false, true, false, true, true] = topNode_443 := by
  rw [show ([false, true, false, false, true, false, true, false, true, true] : List Bool) = [false, true, false, false, true, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_328]
  exact checkUpperTopSplit_right topSplit_328
private theorem topDesc_444 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, false, false, false, false] = topNode_444 := by
  rw [show ([false, true, false, false, true, true, false, false, false, false] : List Bool) = [false, true, false, false, true, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_331]
  exact checkUpperTopSplit_left topSplit_331
private theorem topDesc_445 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, true, false, false, true, true, false, false, false, true] = topNode_445 := by
  rw [show ([false, true, false, false, true, true, false, false, false, true] : List Bool) = [false, true, false, false, true, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_331]
  exact checkUpperTopSplit_right topSplit_331
private theorem topDesc_446 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, false, false, true, true] = topNode_446 := by
  rw [show ([false, false, false, false, false, false, false, false, false, true, true] : List Bool) = [false, false, false, false, false, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_365]
  exact checkUpperTopStep_eq topStep_365
private theorem topDesc_447 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, true, true, true, false] = topNode_447 := by
  rw [show ([false, false, false, false, false, false, false, true, true, true, false] : List Bool) = [false, false, false, false, false, false, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_367]
  exact checkUpperTopSplit_left topSplit_367
private theorem topDesc_448 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, true, true, true, true] = topNode_448 := by
  rw [show ([false, false, false, false, false, false, false, true, true, true, true] : List Bool) = [false, false, false, false, false, false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_367]
  exact checkUpperTopSplit_right topSplit_367
private theorem topDesc_449 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, false, true, false] = topNode_449 := by
  rw [show ([false, false, false, false, false, false, true, false, false, true, false] : List Bool) = [false, false, false, false, false, false, true, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_369]
  exact checkUpperTopSplit_left topSplit_369
private theorem topDesc_450 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, false, true, true] = topNode_450 := by
  rw [show ([false, false, false, false, false, false, true, false, false, true, true] : List Bool) = [false, false, false, false, false, false, true, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_369]
  exact checkUpperTopSplit_right topSplit_369
private theorem topDesc_451 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, false, false] = topNode_451 := by
  rw [show ([false, false, false, false, false, false, true, false, true, false, false] : List Bool) = [false, false, false, false, false, false, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_370]
  exact checkUpperTopSplit_left topSplit_370
private theorem topDesc_452 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, false, true] = topNode_452 := by
  rw [show ([false, false, false, false, false, false, true, false, true, false, true] : List Bool) = [false, false, false, false, false, false, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_370]
  exact checkUpperTopSplit_right topSplit_370
private theorem topDesc_453 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, true, false] = topNode_453 := by
  rw [show ([false, false, false, false, false, false, true, false, true, true, false] : List Bool) = [false, false, false, false, false, false, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_371]
  exact checkUpperTopSplit_left topSplit_371
private theorem topDesc_454 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, true, true] = topNode_454 := by
  rw [show ([false, false, false, false, false, false, true, false, true, true, true] : List Bool) = [false, false, false, false, false, false, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_371]
  exact checkUpperTopSplit_right topSplit_371
private theorem topDesc_455 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, false, false] = topNode_455 := by
  rw [show ([false, false, false, false, false, false, true, true, false, false, false] : List Bool) = [false, false, false, false, false, false, true, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_372]
  exact checkUpperTopSplit_left topSplit_372
private theorem topDesc_456 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, false, true] = topNode_456 := by
  rw [show ([false, false, false, false, false, false, true, true, false, false, true] : List Bool) = [false, false, false, false, false, false, true, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_372]
  exact checkUpperTopSplit_right topSplit_372
private theorem topDesc_457 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, true, false] = topNode_457 := by
  rw [show ([false, false, false, false, false, false, true, true, false, true, false] : List Bool) = [false, false, false, false, false, false, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_373]
  exact checkUpperTopSplit_left topSplit_373
private theorem topDesc_458 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, true, true] = topNode_458 := by
  rw [show ([false, false, false, false, false, false, true, true, false, true, true] : List Bool) = [false, false, false, false, false, false, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_373]
  exact checkUpperTopSplit_right topSplit_373
private theorem topDesc_459 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, true, true, false] = topNode_459 := by
  rw [show ([false, false, false, false, false, false, true, true, true, true, false] : List Bool) = [false, false, false, false, false, false, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_375]
  exact checkUpperTopSplit_left topSplit_375
private theorem topDesc_460 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, true, true, true] = topNode_460 := by
  rw [show ([false, false, false, false, false, false, true, true, true, true, true] : List Bool) = [false, false, false, false, false, false, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_375]
  exact checkUpperTopSplit_right topSplit_375
private theorem topDesc_461 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, false, false, false] = topNode_461 := by
  rw [show ([false, false, false, false, false, true, false, false, false, false, false] : List Bool) = [false, false, false, false, false, true, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_376]
  exact checkUpperTopSplit_left topSplit_376
private theorem topDesc_462 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, false, false, true] = topNode_462 := by
  rw [show ([false, false, false, false, false, true, false, false, false, false, true] : List Bool) = [false, false, false, false, false, true, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_376]
  exact checkUpperTopSplit_right topSplit_376
private theorem topDesc_463 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, false, true, false] = topNode_463 := by
  rw [show ([false, false, false, false, false, true, false, false, false, true, false] : List Bool) = [false, false, false, false, false, true, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_377]
  exact checkUpperTopSplit_left topSplit_377
private theorem topDesc_464 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, false, true, true] = topNode_464 := by
  rw [show ([false, false, false, false, false, true, false, false, false, true, true] : List Bool) = [false, false, false, false, false, true, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_377]
  exact checkUpperTopSplit_right topSplit_377
private theorem topDesc_465 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, false, false] = topNode_465 := by
  rw [show ([false, false, false, false, false, true, false, false, true, false, false] : List Bool) = [false, false, false, false, false, true, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_378]
  exact checkUpperTopSplit_left topSplit_378
private theorem topDesc_466 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, false, true] = topNode_466 := by
  rw [show ([false, false, false, false, false, true, false, false, true, false, true] : List Bool) = [false, false, false, false, false, true, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_378]
  exact checkUpperTopSplit_right topSplit_378
private theorem topDesc_467 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, true, false] = topNode_467 := by
  rw [show ([false, false, false, false, false, true, false, false, true, true, false] : List Bool) = [false, false, false, false, false, true, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_379]
  exact checkUpperTopSplit_left topSplit_379
private theorem topDesc_468 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, true, true] = topNode_468 := by
  rw [show ([false, false, false, false, false, true, false, false, true, true, true] : List Bool) = [false, false, false, false, false, true, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_379]
  exact checkUpperTopSplit_right topSplit_379
private theorem topDesc_469 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, true, false, false, false] = topNode_469 := by
  rw [show ([false, false, false, false, false, true, false, true, false, false, false] : List Bool) = [false, false, false, false, false, true, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_380]
  exact checkUpperTopSplit_left topSplit_380
private theorem topDesc_470 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, true, false, false, true] = topNode_470 := by
  rw [show ([false, false, false, false, false, true, false, true, false, false, true] : List Bool) = [false, false, false, false, false, true, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_380]
  exact checkUpperTopSplit_right topSplit_380
private theorem topDesc_471 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, true, true, false, false] = topNode_471 := by
  rw [show ([false, false, false, false, false, true, true, true, true, false, false] : List Bool) = [false, false, false, false, false, true, true, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_382]
  exact checkUpperTopSplit_left topSplit_382
private theorem topDesc_472 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, true, true, false, true] = topNode_472 := by
  rw [show ([false, false, false, false, false, true, true, true, true, false, true] : List Bool) = [false, false, false, false, false, true, true, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_382]
  exact checkUpperTopSplit_right topSplit_382
private theorem topDesc_473 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, true, true, true, false] = topNode_473 := by
  rw [show ([false, false, false, false, false, true, true, true, true, true, false] : List Bool) = [false, false, false, false, false, true, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_383]
  exact checkUpperTopSplit_left topSplit_383
private theorem topDesc_474 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, true, true, true, true, true] = topNode_474 := by
  rw [show ([false, false, false, false, false, true, true, true, true, true, true] : List Bool) = [false, false, false, false, false, true, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_383]
  exact checkUpperTopSplit_right topSplit_383
private theorem topDesc_475 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, false, false, false, false] = topNode_475 := by
  rw [show ([false, false, false, false, true, false, false, false, false, false, false] : List Bool) = [false, false, false, false, true, false, false, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_384]
  exact checkUpperTopSplit_left topSplit_384
private theorem topDesc_476 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, false, false, false, true] = topNode_476 := by
  rw [show ([false, false, false, false, true, false, false, false, false, false, true] : List Bool) = [false, false, false, false, true, false, false, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_384]
  exact checkUpperTopSplit_right topSplit_384
private theorem topDesc_477 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, false, false, true, false] = topNode_477 := by
  rw [show ([false, false, false, false, true, false, false, false, false, true, false] : List Bool) = [false, false, false, false, true, false, false, false, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_385]
  exact checkUpperTopSplit_left topSplit_385
private theorem topDesc_478 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, false, false, true, true] = topNode_478 := by
  rw [show ([false, false, false, false, true, false, false, false, false, true, true] : List Bool) = [false, false, false, false, true, false, false, false, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_385]
  exact checkUpperTopSplit_right topSplit_385
private theorem topDesc_479 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, false, false, false] = topNode_479 := by
  rw [show ([false, false, false, false, true, false, false, true, false, false, false] : List Bool) = [false, false, false, false, true, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_386]
  exact checkUpperTopSplit_left topSplit_386
private theorem topDesc_480 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, false, false, true] = topNode_480 := by
  rw [show ([false, false, false, false, true, false, false, true, false, false, true] : List Bool) = [false, false, false, false, true, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_386]
  exact checkUpperTopSplit_right topSplit_386
private theorem topDesc_481 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, false, true, false] = topNode_481 := by
  rw [show ([false, false, false, false, true, false, false, true, false, true, false] : List Bool) = [false, false, false, false, true, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_387]
  exact checkUpperTopSplit_left topSplit_387
private theorem topDesc_482 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, false, true, true] = topNode_482 := by
  rw [show ([false, false, false, false, true, false, false, true, false, true, true] : List Bool) = [false, false, false, false, true, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_387]
  exact checkUpperTopSplit_right topSplit_387
private theorem topDesc_483 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, true, false, false] = topNode_483 := by
  rw [show ([false, false, false, false, true, false, false, true, true, false, false] : List Bool) = [false, false, false, false, true, false, false, true, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_388]
  exact checkUpperTopSplit_left topSplit_388
private theorem topDesc_484 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, true, false, true] = topNode_484 := by
  rw [show ([false, false, false, false, true, false, false, true, true, false, true] : List Bool) = [false, false, false, false, true, false, false, true, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_388]
  exact checkUpperTopSplit_right topSplit_388
private theorem topDesc_485 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, true, true, false] = topNode_485 := by
  rw [show ([false, false, false, false, true, false, false, true, true, true, false] : List Bool) = [false, false, false, false, true, false, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_389]
  exact checkUpperTopSplit_left topSplit_389
private theorem topDesc_486 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, true, true, true] = topNode_486 := by
  rw [show ([false, false, false, false, true, false, false, true, true, true, true] : List Bool) = [false, false, false, false, true, false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_389]
  exact checkUpperTopSplit_right topSplit_389
private theorem topDesc_487 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, true, false, true, false] = topNode_487 := by
  rw [show ([false, false, false, false, true, true, true, true, false, true, false] : List Bool) = [false, false, false, false, true, true, true, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_393]
  exact checkUpperTopSplit_left topSplit_393
private theorem topDesc_488 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, true, true, true, false, true, true] = topNode_488 := by
  rw [show ([false, false, false, false, true, true, true, true, false, true, true] : List Bool) = [false, false, false, false, true, true, true, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_393]
  exact checkUpperTopSplit_right topSplit_393
private theorem topDesc_489 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, false, true, false, false] = topNode_489 := by
  rw [show ([false, false, false, true, false, false, false, false, true, false, false] : List Bool) = [false, false, false, true, false, false, false, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_398]
  exact checkUpperTopSplit_left topSplit_398
private theorem topDesc_490 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, false, true, false, true] = topNode_490 := by
  rw [show ([false, false, false, true, false, false, false, false, true, false, true] : List Bool) = [false, false, false, true, false, false, false, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_398]
  exact checkUpperTopSplit_right topSplit_398
private theorem topDesc_491 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, true, true, true, false] = topNode_491 := by
  rw [show ([false, false, false, true, false, false, false, true, true, true, false] : List Bool) = [false, false, false, true, false, false, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_401]
  exact checkUpperTopSplit_left topSplit_401
private theorem topDesc_492 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, false, true, true, true, true] = topNode_492 := by
  rw [show ([false, false, false, true, false, false, false, true, true, true, true] : List Bool) = [false, false, false, true, false, false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_401]
  exact checkUpperTopSplit_right topSplit_401
private theorem topDesc_493 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, false, false, false, false] = topNode_493 := by
  rw [show ([false, false, false, true, false, false, true, false, false, false, false] : List Bool) = [false, false, false, true, false, false, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_402]
  exact checkUpperTopSplit_left topSplit_402
private theorem topDesc_494 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, false, true, false, false, false, true] = topNode_494 := by
  rw [show ([false, false, false, true, false, false, true, false, false, false, true] : List Bool) = [false, false, false, true, false, false, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_402]
  exact checkUpperTopSplit_right topSplit_402
private theorem topDesc_495 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, false, true, false, false] = topNode_495 := by
  rw [show ([false, false, false, true, false, true, true, false, true, false, false] : List Bool) = [false, false, false, true, false, true, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_418]
  exact checkUpperTopSplit_left topSplit_418
private theorem topDesc_496 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, true, false, true, true, false, true, false, true] = topNode_496 := by
  rw [show ([false, false, false, true, false, true, true, false, true, false, true] : List Bool) = [false, false, false, true, false, true, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_418]
  exact checkUpperTopSplit_right topSplit_418
private theorem topDesc_497 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, false, false, true, true, true] = topNode_497 := by
  rw [show ([false, false, false, false, false, false, false, false, false, true, true, true] : List Bool) = [false, false, false, false, false, false, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_446]
  exact checkUpperTopStep_eq topStep_446
private theorem topDesc_498 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, false, true, false] = topNode_498 := by
  rw [show ([false, false, false, false, false, false, true, false, true, false, true, false] : List Bool) = [false, false, false, false, false, false, true, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_452]
  exact checkUpperTopSplit_left topSplit_452
private theorem topDesc_499 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, false, true, true] = topNode_499 := by
  rw [show ([false, false, false, false, false, false, true, false, true, false, true, true] : List Bool) = [false, false, false, false, false, false, true, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_452]
  exact checkUpperTopSplit_right topSplit_452
private theorem topDesc_500 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, true, true, false] = topNode_500 := by
  rw [show ([false, false, false, false, false, false, true, false, true, true, true, false] : List Bool) = [false, false, false, false, false, false, true, false, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_454]
  exact checkUpperTopSplit_left topSplit_454
private theorem topDesc_501 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, false, true, true, true, true] = topNode_501 := by
  rw [show ([false, false, false, false, false, false, true, false, true, true, true, true] : List Bool) = [false, false, false, false, false, false, true, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_454]
  exact checkUpperTopSplit_right topSplit_454
private theorem topDesc_502 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, false, false, false] = topNode_502 := by
  rw [show ([false, false, false, false, false, false, true, true, false, false, false, false] : List Bool) = [false, false, false, false, false, false, true, true, false, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_455]
  exact checkUpperTopSplit_left topSplit_455
private theorem topDesc_503 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, false, false, true] = topNode_503 := by
  rw [show ([false, false, false, false, false, false, true, true, false, false, false, true] : List Bool) = [false, false, false, false, false, false, true, true, false, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_455]
  exact checkUpperTopSplit_right topSplit_455
private theorem topDesc_504 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, true, false, false] = topNode_504 := by
  rw [show ([false, false, false, false, false, false, true, true, false, true, false, false] : List Bool) = [false, false, false, false, false, false, true, true, false, true, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_457]
  exact checkUpperTopSplit_left topSplit_457
private theorem topDesc_505 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, false, true, false, true] = topNode_505 := by
  rw [show ([false, false, false, false, false, false, true, true, false, true, false, true] : List Bool) = [false, false, false, false, false, false, true, true, false, true, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_457]
  exact checkUpperTopSplit_right topSplit_457
private theorem topDesc_506 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, true, true, true, false] = topNode_506 := by
  rw [show ([false, false, false, false, false, false, true, true, true, true, true, false] : List Bool) = [false, false, false, false, false, false, true, true, true, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_460]
  exact checkUpperTopSplit_left topSplit_460
private theorem topDesc_507 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, true, true, true, true, true, true] = topNode_507 := by
  rw [show ([false, false, false, false, false, false, true, true, true, true, true, true] : List Bool) = [false, false, false, false, false, false, true, true, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_460]
  exact checkUpperTopSplit_right topSplit_460
private theorem topDesc_508 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, false, true, true, false] = topNode_508 := by
  rw [show ([false, false, false, false, false, true, false, false, false, true, true, false] : List Bool) = [false, false, false, false, false, true, false, false, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_464]
  exact checkUpperTopSplit_left topSplit_464
private theorem topDesc_509 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, false, true, true, true] = topNode_509 := by
  rw [show ([false, false, false, false, false, true, false, false, false, true, true, true] : List Bool) = [false, false, false, false, false, true, false, false, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_464]
  exact checkUpperTopSplit_right topSplit_464
private theorem topDesc_510 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, false, false, false] = topNode_510 := by
  rw [show ([false, false, false, false, false, true, false, false, true, false, false, false] : List Bool) = [false, false, false, false, false, true, false, false, true, false, false] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_465]
  exact checkUpperTopSplit_left topSplit_465
private theorem topDesc_511 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, false, false, true] = topNode_511 := by
  rw [show ([false, false, false, false, false, true, false, false, true, false, false, true] : List Bool) = [false, false, false, false, false, true, false, false, true, false, false] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_465]
  exact checkUpperTopSplit_right topSplit_465
private theorem topDesc_512 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, false, true, false] = topNode_512 := by
  rw [show ([false, false, false, false, false, true, false, false, true, false, true, false] : List Bool) = [false, false, false, false, false, true, false, false, true, false, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_466]
  exact checkUpperTopSplit_left topSplit_466
private theorem topDesc_513 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, true, false, false, true, false, true, true] = topNode_513 := by
  rw [show ([false, false, false, false, false, true, false, false, true, false, true, true] : List Bool) = [false, false, false, false, false, true, false, false, true, false, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_466]
  exact checkUpperTopSplit_right topSplit_466
private theorem topDesc_514 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, false, true, true, false] = topNode_514 := by
  rw [show ([false, false, false, false, true, false, false, true, false, true, true, false] : List Bool) = [false, false, false, false, true, false, false, true, false, true, true] ++ [false] from rfl, followUpperPanelPath_snoc, topDesc_482]
  exact checkUpperTopSplit_left topSplit_482
private theorem topDesc_515 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, true, false, false, true, false, true, true, true] = topNode_515 := by
  rw [show ([false, false, false, false, true, false, false, true, false, true, true, true] : List Bool) = [false, false, false, false, true, false, false, true, false, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_482]
  exact checkUpperTopSplit_right topSplit_482
private theorem topDesc_516 : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) [false, false, false, false, false, false, false, false, false, true, true, true, true] = topNode_516 := by
  rw [show ([false, false, false, false, false, false, false, false, false, true, true, true, true] : List Bool) = [false, false, false, false, false, false, false, false, false, true, true, true] ++ [true] from rfl, followUpperPanelPath_snoc, topDesc_497]
  exact checkUpperTopStep_eq topStep_497

theorem upPath_000_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_000 = (upMP_000, upHP_000, upL_000, upAct_000, upPolys_000) := topDesc_516
theorem upPath_001_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_001 = (upMP_001, upHP_001, upL_001, upAct_001, upPolys_001) := topDesc_248
theorem upPath_002_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_002 = (upMP_002, upHP_002, upL_002, upAct_002, upPolys_002) := topDesc_249
theorem upPath_003_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_003 = (upMP_003, upHP_003, upL_003, upAct_003, upPolys_003) := topDesc_366
theorem upPath_004_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_004 = (upMP_004, upHP_004, upL_004, upAct_004, upPolys_004) := topDesc_447
theorem upPath_005_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_005 = (upMP_005, upHP_005, upL_005, upAct_005, upPolys_005) := topDesc_448
theorem upPath_006_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_006 = (upMP_006, upHP_006, upL_006, upAct_006, upPolys_006) := topDesc_368
theorem upPath_007_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_007 = (upMP_007, upHP_007, upL_007, upAct_007, upPolys_007) := topDesc_449
theorem upPath_008_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_008 = (upMP_008, upHP_008, upL_008, upAct_008, upPolys_008) := topDesc_450
theorem upPath_009_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_009 = (upMP_009, upHP_009, upL_009, upAct_009, upPolys_009) := topDesc_451
theorem upPath_010_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_010 = (upMP_010, upHP_010, upL_010, upAct_010, upPolys_010) := topDesc_498
theorem upPath_011_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_011 = (upMP_011, upHP_011, upL_011, upAct_011, upPolys_011) := topDesc_499
theorem upPath_012_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_012 = (upMP_012, upHP_012, upL_012, upAct_012, upPolys_012) := topDesc_453
theorem upPath_013_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_013 = (upMP_013, upHP_013, upL_013, upAct_013, upPolys_013) := topDesc_500
theorem upPath_014_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_014 = (upMP_014, upHP_014, upL_014, upAct_014, upPolys_014) := topDesc_501
theorem upPath_015_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_015 = (upMP_015, upHP_015, upL_015, upAct_015, upPolys_015) := topDesc_502
theorem upPath_016_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_016 = (upMP_016, upHP_016, upL_016, upAct_016, upPolys_016) := topDesc_503
theorem upPath_017_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_017 = (upMP_017, upHP_017, upL_017, upAct_017, upPolys_017) := topDesc_456
theorem upPath_018_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_018 = (upMP_018, upHP_018, upL_018, upAct_018, upPolys_018) := topDesc_504
theorem upPath_019_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_019 = (upMP_019, upHP_019, upL_019, upAct_019, upPolys_019) := topDesc_505
theorem upPath_020_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_020 = (upMP_020, upHP_020, upL_020, upAct_020, upPolys_020) := topDesc_458
theorem upPath_021_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_021 = (upMP_021, upHP_021, upL_021, upAct_021, upPolys_021) := topDesc_374
theorem upPath_022_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_022 = (upMP_022, upHP_022, upL_022, upAct_022, upPolys_022) := topDesc_459
theorem upPath_023_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_023 = (upMP_023, upHP_023, upL_023, upAct_023, upPolys_023) := topDesc_506
theorem upPath_024_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_024 = (upMP_024, upHP_024, upL_024, upAct_024, upPolys_024) := topDesc_507
theorem upPath_025_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_025 = (upMP_025, upHP_025, upL_025, upAct_025, upPolys_025) := topDesc_461
theorem upPath_026_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_026 = (upMP_026, upHP_026, upL_026, upAct_026, upPolys_026) := topDesc_462
theorem upPath_027_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_027 = (upMP_027, upHP_027, upL_027, upAct_027, upPolys_027) := topDesc_463
theorem upPath_028_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_028 = (upMP_028, upHP_028, upL_028, upAct_028, upPolys_028) := topDesc_508
theorem upPath_029_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_029 = (upMP_029, upHP_029, upL_029, upAct_029, upPolys_029) := topDesc_509
theorem upPath_030_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_030 = (upMP_030, upHP_030, upL_030, upAct_030, upPolys_030) := topDesc_510
theorem upPath_031_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_031 = (upMP_031, upHP_031, upL_031, upAct_031, upPolys_031) := topDesc_511
theorem upPath_032_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_032 = (upMP_032, upHP_032, upL_032, upAct_032, upPolys_032) := topDesc_512
theorem upPath_033_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_033 = (upMP_033, upHP_033, upL_033, upAct_033, upPolys_033) := topDesc_513
theorem upPath_034_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_034 = (upMP_034, upHP_034, upL_034, upAct_034, upPolys_034) := topDesc_467
theorem upPath_035_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_035 = (upMP_035, upHP_035, upL_035, upAct_035, upPolys_035) := topDesc_468
theorem upPath_036_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_036 = (upMP_036, upHP_036, upL_036, upAct_036, upPolys_036) := topDesc_469
theorem upPath_037_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_037 = (upMP_037, upHP_037, upL_037, upAct_037, upPolys_037) := topDesc_470
theorem upPath_038_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_038 = (upMP_038, upHP_038, upL_038, upAct_038, upPolys_038) := topDesc_381
theorem upPath_039_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_039 = (upMP_039, upHP_039, upL_039, upAct_039, upPolys_039) := topDesc_258
theorem upPath_040_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_040 = (upMP_040, upHP_040, upL_040, upAct_040, upPolys_040) := topDesc_163
theorem upPath_041_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_041 = (upMP_041, upHP_041, upL_041, upAct_041, upPolys_041) := topDesc_259
theorem upPath_042_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_042 = (upMP_042, upHP_042, upL_042, upAct_042, upPolys_042) := topDesc_471
theorem upPath_043_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_043 = (upMP_043, upHP_043, upL_043, upAct_043, upPolys_043) := topDesc_472
theorem upPath_044_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_044 = (upMP_044, upHP_044, upL_044, upAct_044, upPolys_044) := topDesc_473
theorem upPath_045_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_045 = (upMP_045, upHP_045, upL_045, upAct_045, upPolys_045) := topDesc_474
theorem upPath_046_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_046 = (upMP_046, upHP_046, upL_046, upAct_046, upPolys_046) := topDesc_475
theorem upPath_047_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_047 = (upMP_047, upHP_047, upL_047, upAct_047, upPolys_047) := topDesc_476
theorem upPath_048_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_048 = (upMP_048, upHP_048, upL_048, upAct_048, upPolys_048) := topDesc_477
theorem upPath_049_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_049 = (upMP_049, upHP_049, upL_049, upAct_049, upPolys_049) := topDesc_478
theorem upPath_050_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_050 = (upMP_050, upHP_050, upL_050, upAct_050, upPolys_050) := topDesc_262
theorem upPath_051_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_051 = (upMP_051, upHP_051, upL_051, upAct_051, upPolys_051) := topDesc_479
theorem upPath_052_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_052 = (upMP_052, upHP_052, upL_052, upAct_052, upPolys_052) := topDesc_480
theorem upPath_053_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_053 = (upMP_053, upHP_053, upL_053, upAct_053, upPolys_053) := topDesc_481
theorem upPath_054_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_054 = (upMP_054, upHP_054, upL_054, upAct_054, upPolys_054) := topDesc_514
theorem upPath_055_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_055 = (upMP_055, upHP_055, upL_055, upAct_055, upPolys_055) := topDesc_515
theorem upPath_056_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_056 = (upMP_056, upHP_056, upL_056, upAct_056, upPolys_056) := topDesc_483
theorem upPath_057_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_057 = (upMP_057, upHP_057, upL_057, upAct_057, upPolys_057) := topDesc_484
theorem upPath_058_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_058 = (upMP_058, upHP_058, upL_058, upAct_058, upPolys_058) := topDesc_485
theorem upPath_059_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_059 = (upMP_059, upHP_059, upL_059, upAct_059, upPolys_059) := topDesc_486
theorem upPath_060_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_060 = (upMP_060, upHP_060, upL_060, upAct_060, upPolys_060) := topDesc_390
theorem upPath_061_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_061 = (upMP_061, upHP_061, upL_061, upAct_061, upPolys_061) := topDesc_391
theorem upPath_062_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_062 = (upMP_062, upHP_062, upL_062, upAct_062, upPolys_062) := topDesc_266
theorem upPath_063_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_063 = (upMP_063, upHP_063, upL_063, upAct_063, upPolys_063) := topDesc_168
theorem upPath_064_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_064 = (upMP_064, upHP_064, upL_064, upAct_064, upPolys_064) := topDesc_99
theorem upPath_065_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_065 = (upMP_065, upHP_065, upL_065, upAct_065, upPolys_065) := topDesc_267
theorem upPath_066_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_066 = (upMP_066, upHP_066, upL_066, upAct_066, upPolys_066) := topDesc_268
theorem upPath_067_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_067 = (upMP_067, upHP_067, upL_067, upAct_067, upPolys_067) := topDesc_392
theorem upPath_068_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_068 = (upMP_068, upHP_068, upL_068, upAct_068, upPolys_068) := topDesc_487
theorem upPath_069_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_069 = (upMP_069, upHP_069, upL_069, upAct_069, upPolys_069) := topDesc_488
theorem upPath_070_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_070 = (upMP_070, upHP_070, upL_070, upAct_070, upPolys_070) := topDesc_394
theorem upPath_071_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_071 = (upMP_071, upHP_071, upL_071, upAct_071, upPolys_071) := topDesc_395
theorem upPath_072_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_072 = (upMP_072, upHP_072, upL_072, upAct_072, upPolys_072) := topDesc_396
theorem upPath_073_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_073 = (upMP_073, upHP_073, upL_073, upAct_073, upPolys_073) := topDesc_397
theorem upPath_074_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_074 = (upMP_074, upHP_074, upL_074, upAct_074, upPolys_074) := topDesc_489
theorem upPath_075_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_075 = (upMP_075, upHP_075, upL_075, upAct_075, upPolys_075) := topDesc_490
theorem upPath_076_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_076 = (upMP_076, upHP_076, upL_076, upAct_076, upPolys_076) := topDesc_399
theorem upPath_077_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_077 = (upMP_077, upHP_077, upL_077, upAct_077, upPolys_077) := topDesc_273
theorem upPath_078_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_078 = (upMP_078, upHP_078, upL_078, upAct_078, upPolys_078) := topDesc_400
theorem upPath_079_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_079 = (upMP_079, upHP_079, upL_079, upAct_079, upPolys_079) := topDesc_491
theorem upPath_080_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_080 = (upMP_080, upHP_080, upL_080, upAct_080, upPolys_080) := topDesc_492
theorem upPath_081_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_081 = (upMP_081, upHP_081, upL_081, upAct_081, upPolys_081) := topDesc_493
theorem upPath_082_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_082 = (upMP_082, upHP_082, upL_082, upAct_082, upPolys_082) := topDesc_494
theorem upPath_083_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_083 = (upMP_083, upHP_083, upL_083, upAct_083, upPolys_083) := topDesc_403
theorem upPath_084_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_084 = (upMP_084, upHP_084, upL_084, upAct_084, upPolys_084) := topDesc_404
theorem upPath_085_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_085 = (upMP_085, upHP_085, upL_085, upAct_085, upPolys_085) := topDesc_405
theorem upPath_086_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_086 = (upMP_086, upHP_086, upL_086, upAct_086, upPolys_086) := topDesc_406
theorem upPath_087_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_087 = (upMP_087, upHP_087, upL_087, upAct_087, upPolys_087) := topDesc_407
theorem upPath_088_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_088 = (upMP_088, upHP_088, upL_088, upAct_088, upPolys_088) := topDesc_408
theorem upPath_089_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_089 = (upMP_089, upHP_089, upL_089, upAct_089, upPolys_089) := topDesc_409
theorem upPath_090_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_090 = (upMP_090, upHP_090, upL_090, upAct_090, upPolys_090) := topDesc_410
theorem upPath_091_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_091 = (upMP_091, upHP_091, upL_091, upAct_091, upPolys_091) := topDesc_411
theorem upPath_092_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_092 = (upMP_092, upHP_092, upL_092, upAct_092, upPolys_092) := topDesc_412
theorem upPath_093_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_093 = (upMP_093, upHP_093, upL_093, upAct_093, upPolys_093) := topDesc_413
theorem upPath_094_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_094 = (upMP_094, upHP_094, upL_094, upAct_094, upPolys_094) := topDesc_281
theorem upPath_095_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_095 = (upMP_095, upHP_095, upL_095, upAct_095, upPolys_095) := topDesc_414
theorem upPath_096_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_096 = (upMP_096, upHP_096, upL_096, upAct_096, upPolys_096) := topDesc_415
theorem upPath_097_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_097 = (upMP_097, upHP_097, upL_097, upAct_097, upPolys_097) := topDesc_416
theorem upPath_098_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_098 = (upMP_098, upHP_098, upL_098, upAct_098, upPolys_098) := topDesc_417
theorem upPath_099_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_099 = (upMP_099, upHP_099, upL_099, upAct_099, upPolys_099) := topDesc_495
theorem upPath_100_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_100 = (upMP_100, upHP_100, upL_100, upAct_100, upPolys_100) := topDesc_496
theorem upPath_101_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_101 = (upMP_101, upHP_101, upL_101, upAct_101, upPolys_101) := topDesc_419
theorem upPath_102_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_102 = (upMP_102, upHP_102, upL_102, upAct_102, upPolys_102) := topDesc_420
theorem upPath_103_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_103 = (upMP_103, upHP_103, upL_103, upAct_103, upPolys_103) := topDesc_421
theorem upPath_104_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_104 = (upMP_104, upHP_104, upL_104, upAct_104, upPolys_104) := topDesc_286
theorem upPath_105_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_105 = (upMP_105, upHP_105, upL_105, upAct_105, upPolys_105) := topDesc_287
theorem upPath_106_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_106 = (upMP_106, upHP_106, upL_106, upAct_106, upPolys_106) := topDesc_288
theorem upPath_107_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_107 = (upMP_107, upHP_107, upL_107, upAct_107, upPolys_107) := topDesc_180
theorem upPath_108_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_108 = (upMP_108, upHP_108, upL_108, upAct_108, upPolys_108) := topDesc_106
theorem upPath_109_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_109 = (upMP_109, upHP_109, upL_109, upAct_109, upPolys_109) := topDesc_54
theorem upPath_110_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_110 = (upMP_110, upHP_110, upL_110, upAct_110, upPolys_110) := topDesc_55
theorem upPath_111_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_111 = (upMP_111, upHP_111, upL_111, upAct_111, upPolys_111) := topDesc_56
theorem upPath_112_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_112 = (upMP_112, upHP_112, upL_112, upAct_112, upPolys_112) := topDesc_181
theorem upPath_113_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_113 = (upMP_113, upHP_113, upL_113, upAct_113, upPolys_113) := topDesc_422
theorem upPath_114_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_114 = (upMP_114, upHP_114, upL_114, upAct_114, upPolys_114) := topDesc_423
theorem upPath_115_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_115 = (upMP_115, upHP_115, upL_115, upAct_115, upPolys_115) := topDesc_290
theorem upPath_116_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_116 = (upMP_116, upHP_116, upL_116, upAct_116, upPolys_116) := topDesc_291
theorem upPath_117_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_117 = (upMP_117, upHP_117, upL_117, upAct_117, upPolys_117) := topDesc_424
theorem upPath_118_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_118 = (upMP_118, upHP_118, upL_118, upAct_118, upPolys_118) := topDesc_425
theorem upPath_119_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_119 = (upMP_119, upHP_119, upL_119, upAct_119, upPolys_119) := topDesc_293
theorem upPath_120_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_120 = (upMP_120, upHP_120, upL_120, upAct_120, upPolys_120) := topDesc_294
theorem upPath_121_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_121 = (upMP_121, upHP_121, upL_121, upAct_121, upPolys_121) := topDesc_426
theorem upPath_122_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_122 = (upMP_122, upHP_122, upL_122, upAct_122, upPolys_122) := topDesc_427
theorem upPath_123_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_123 = (upMP_123, upHP_123, upL_123, upAct_123, upPolys_123) := topDesc_296
theorem upPath_124_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_124 = (upMP_124, upHP_124, upL_124, upAct_124, upPolys_124) := topDesc_297
theorem upPath_125_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_125 = (upMP_125, upHP_125, upL_125, upAct_125, upPolys_125) := topDesc_298
theorem upPath_126_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_126 = (upMP_126, upHP_126, upL_126, upAct_126, upPolys_126) := topDesc_428
theorem upPath_127_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_127 = (upMP_127, upHP_127, upL_127, upAct_127, upPolys_127) := topDesc_429
theorem upPath_128_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_128 = (upMP_128, upHP_128, upL_128, upAct_128, upPolys_128) := topDesc_300
theorem upPath_129_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_129 = (upMP_129, upHP_129, upL_129, upAct_129, upPolys_129) := topDesc_301
theorem upPath_130_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_130 = (upMP_130, upHP_130, upL_130, upAct_130, upPolys_130) := topDesc_302
theorem upPath_131_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_131 = (upMP_131, upHP_131, upL_131, upAct_131, upPolys_131) := topDesc_111
theorem upPath_132_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_132 = (upMP_132, upHP_132, upL_132, upAct_132, upPolys_132) := topDesc_112
theorem upPath_133_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_133 = (upMP_133, upHP_133, upL_133, upAct_133, upPolys_133) := topDesc_303
theorem upPath_134_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_134 = (upMP_134, upHP_134, upL_134, upAct_134, upPolys_134) := topDesc_430
theorem upPath_135_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_135 = (upMP_135, upHP_135, upL_135, upAct_135, upPolys_135) := topDesc_431
theorem upPath_136_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_136 = (upMP_136, upHP_136, upL_136, upAct_136, upPolys_136) := topDesc_432
theorem upPath_137_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_137 = (upMP_137, upHP_137, upL_137, upAct_137, upPolys_137) := topDesc_433
theorem upPath_138_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_138 = (upMP_138, upHP_138, upL_138, upAct_138, upPolys_138) := topDesc_434
theorem upPath_139_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_139 = (upMP_139, upHP_139, upL_139, upAct_139, upPolys_139) := topDesc_435
theorem upPath_140_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_140 = (upMP_140, upHP_140, upL_140, upAct_140, upPolys_140) := topDesc_307
theorem upPath_141_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_141 = (upMP_141, upHP_141, upL_141, upAct_141, upPolys_141) := topDesc_308
theorem upPath_142_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_142 = (upMP_142, upHP_142, upL_142, upAct_142, upPolys_142) := topDesc_309
theorem upPath_143_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_143 = (upMP_143, upHP_143, upL_143, upAct_143, upPolys_143) := topDesc_310
theorem upPath_144_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_144 = (upMP_144, upHP_144, upL_144, upAct_144, upPolys_144) := topDesc_311
theorem upPath_145_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_145 = (upMP_145, upHP_145, upL_145, upAct_145, upPolys_145) := topDesc_312
theorem upPath_146_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_146 = (upMP_146, upHP_146, upL_146, upAct_146, upPolys_146) := topDesc_313
theorem upPath_147_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_147 = (upMP_147, upHP_147, upL_147, upAct_147, upPolys_147) := topDesc_314
theorem upPath_148_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_148 = (upMP_148, upHP_148, upL_148, upAct_148, upPolys_148) := topDesc_195
theorem upPath_149_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_149 = (upMP_149, upHP_149, upL_149, upAct_149, upPolys_149) := topDesc_196
theorem upPath_150_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_150 = (upMP_150, upHP_150, upL_150, upAct_150, upPolys_150) := topDesc_315
theorem upPath_151_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_151 = (upMP_151, upHP_151, upL_151, upAct_151, upPolys_151) := topDesc_436
theorem upPath_152_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_152 = (upMP_152, upHP_152, upL_152, upAct_152, upPolys_152) := topDesc_437
theorem upPath_153_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_153 = (upMP_153, upHP_153, upL_153, upAct_153, upPolys_153) := topDesc_317
theorem upPath_154_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_154 = (upMP_154, upHP_154, upL_154, upAct_154, upPolys_154) := topDesc_438
theorem upPath_155_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_155 = (upMP_155, upHP_155, upL_155, upAct_155, upPolys_155) := topDesc_439
theorem upPath_156_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_156 = (upMP_156, upHP_156, upL_156, upAct_156, upPolys_156) := topDesc_118
theorem upPath_157_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_157 = (upMP_157, upHP_157, upL_157, upAct_157, upPolys_157) := topDesc_119
theorem upPath_158_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_158 = (upMP_158, upHP_158, upL_158, upAct_158, upPolys_158) := topDesc_199
theorem upPath_159_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_159 = (upMP_159, upHP_159, upL_159, upAct_159, upPolys_159) := topDesc_319
theorem upPath_160_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_160 = (upMP_160, upHP_160, upL_160, upAct_160, upPolys_160) := topDesc_320
theorem upPath_161_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_161 = (upMP_161, upHP_161, upL_161, upAct_161, upPolys_161) := topDesc_440
theorem upPath_162_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_162 = (upMP_162, upHP_162, upL_162, upAct_162, upPolys_162) := topDesc_441
theorem upPath_163_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_163 = (upMP_163, upHP_163, upL_163, upAct_163, upPolys_163) := topDesc_322
theorem upPath_164_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_164 = (upMP_164, upHP_164, upL_164, upAct_164, upPolys_164) := topDesc_323
theorem upPath_165_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_165 = (upMP_165, upHP_165, upL_165, upAct_165, upPolys_165) := topDesc_324
theorem upPath_166_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_166 = (upMP_166, upHP_166, upL_166, upAct_166, upPolys_166) := topDesc_122
theorem upPath_167_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_167 = (upMP_167, upHP_167, upL_167, upAct_167, upPolys_167) := topDesc_325
theorem upPath_168_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_168 = (upMP_168, upHP_168, upL_168, upAct_168, upPolys_168) := topDesc_326
theorem upPath_169_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_169 = (upMP_169, upHP_169, upL_169, upAct_169, upPolys_169) := topDesc_204
theorem upPath_170_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_170 = (upMP_170, upHP_170, upL_170, upAct_170, upPolys_170) := topDesc_327
theorem upPath_171_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_171 = (upMP_171, upHP_171, upL_171, upAct_171, upPolys_171) := topDesc_442
theorem upPath_172_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_172 = (upMP_172, upHP_172, upL_172, upAct_172, upPolys_172) := topDesc_443
theorem upPath_173_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_173 = (upMP_173, upHP_173, upL_173, upAct_173, upPolys_173) := topDesc_329
theorem upPath_174_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_174 = (upMP_174, upHP_174, upL_174, upAct_174, upPolys_174) := topDesc_330
theorem upPath_175_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_175 = (upMP_175, upHP_175, upL_175, upAct_175, upPolys_175) := topDesc_444
theorem upPath_176_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_176 = (upMP_176, upHP_176, upL_176, upAct_176, upPolys_176) := topDesc_445
theorem upPath_177_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_177 = (upMP_177, upHP_177, upL_177, upAct_177, upPolys_177) := topDesc_332
theorem upPath_178_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_178 = (upMP_178, upHP_178, upL_178, upAct_178, upPolys_178) := topDesc_333
theorem upPath_179_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_179 = (upMP_179, upHP_179, upL_179, upAct_179, upPolys_179) := topDesc_334
theorem upPath_180_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_180 = (upMP_180, upHP_180, upL_180, upAct_180, upPolys_180) := topDesc_126
theorem upPath_181_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_181 = (upMP_181, upHP_181, upL_181, upAct_181, upPolys_181) := topDesc_67
theorem upPath_182_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_182 = (upMP_182, upHP_182, upL_182, upAct_182, upPolys_182) := topDesc_68
theorem upPath_183_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_183 = (upMP_183, upHP_183, upL_183, upAct_183, upPolys_183) := topDesc_127
theorem upPath_184_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_184 = (upMP_184, upHP_184, upL_184, upAct_184, upPolys_184) := topDesc_128
theorem upPath_185_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_185 = (upMP_185, upHP_185, upL_185, upAct_185, upPolys_185) := topDesc_335
theorem upPath_186_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_186 = (upMP_186, upHP_186, upL_186, upAct_186, upPolys_186) := topDesc_336
theorem upPath_187_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_187 = (upMP_187, upHP_187, upL_187, upAct_187, upPolys_187) := topDesc_210
theorem upPath_188_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_188 = (upMP_188, upHP_188, upL_188, upAct_188, upPolys_188) := topDesc_337
theorem upPath_189_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_189 = (upMP_189, upHP_189, upL_189, upAct_189, upPolys_189) := topDesc_338
theorem upPath_190_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_190 = (upMP_190, upHP_190, upL_190, upAct_190, upPolys_190) := topDesc_212
theorem upPath_191_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_191 = (upMP_191, upHP_191, upL_191, upAct_191, upPolys_191) := topDesc_339
theorem upPath_192_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_192 = (upMP_192, upHP_192, upL_192, upAct_192, upPolys_192) := topDesc_340
theorem upPath_193_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_193 = (upMP_193, upHP_193, upL_193, upAct_193, upPolys_193) := topDesc_341
theorem upPath_194_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_194 = (upMP_194, upHP_194, upL_194, upAct_194, upPolys_194) := topDesc_342
theorem upPath_195_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_195 = (upMP_195, upHP_195, upL_195, upAct_195, upPolys_195) := topDesc_215
theorem upPath_196_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_196 = (upMP_196, upHP_196, upL_196, upAct_196, upPolys_196) := topDesc_216
theorem upPath_197_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_197 = (upMP_197, upHP_197, upL_197, upAct_197, upPolys_197) := topDesc_72
theorem upPath_198_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_198 = (upMP_198, upHP_198, upL_198, upAct_198, upPolys_198) := topDesc_73
theorem upPath_199_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_199 = (upMP_199, upHP_199, upL_199, upAct_199, upPolys_199) := topDesc_217
theorem upPath_200_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_200 = (upMP_200, upHP_200, upL_200, upAct_200, upPolys_200) := topDesc_343
theorem upPath_201_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_201 = (upMP_201, upHP_201, upL_201, upAct_201, upPolys_201) := topDesc_344
theorem upPath_202_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_202 = (upMP_202, upHP_202, upL_202, upAct_202, upPolys_202) := topDesc_345
theorem upPath_203_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_203 = (upMP_203, upHP_203, upL_203, upAct_203, upPolys_203) := topDesc_346
theorem upPath_204_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_204 = (upMP_204, upHP_204, upL_204, upAct_204, upPolys_204) := topDesc_347
theorem upPath_205_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_205 = (upMP_205, upHP_205, upL_205, upAct_205, upPolys_205) := topDesc_348
theorem upPath_206_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_206 = (upMP_206, upHP_206, upL_206, upAct_206, upPolys_206) := topDesc_221
theorem upPath_207_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_207 = (upMP_207, upHP_207, upL_207, upAct_207, upPolys_207) := topDesc_349
theorem upPath_208_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_208 = (upMP_208, upHP_208, upL_208, upAct_208, upPolys_208) := topDesc_350
theorem upPath_209_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_209 = (upMP_209, upHP_209, upL_209, upAct_209, upPolys_209) := topDesc_351
theorem upPath_210_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_210 = (upMP_210, upHP_210, upL_210, upAct_210, upPolys_210) := topDesc_352
theorem upPath_211_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_211 = (upMP_211, upHP_211, upL_211, upAct_211, upPolys_211) := topDesc_353
theorem upPath_212_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_212 = (upMP_212, upHP_212, upL_212, upAct_212, upPolys_212) := topDesc_354
theorem upPath_213_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_213 = (upMP_213, upHP_213, upL_213, upAct_213, upPolys_213) := topDesc_355
theorem upPath_214_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_214 = (upMP_214, upHP_214, upL_214, upAct_214, upPolys_214) := topDesc_356
theorem upPath_215_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_215 = (upMP_215, upHP_215, upL_215, upAct_215, upPolys_215) := topDesc_226
theorem upPath_216_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_216 = (upMP_216, upHP_216, upL_216, upAct_216, upPolys_216) := topDesc_357
theorem upPath_217_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_217 = (upMP_217, upHP_217, upL_217, upAct_217, upPolys_217) := topDesc_358
theorem upPath_218_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_218 = (upMP_218, upHP_218, upL_218, upAct_218, upPolys_218) := topDesc_228
theorem upPath_219_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_219 = (upMP_219, upHP_219, upL_219, upAct_219, upPolys_219) := topDesc_229
theorem upPath_220_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_220 = (upMP_220, upHP_220, upL_220, upAct_220, upPolys_220) := topDesc_230
theorem upPath_221_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_221 = (upMP_221, upHP_221, upL_221, upAct_221, upPolys_221) := topDesc_231
theorem upPath_222_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_222 = (upMP_222, upHP_222, upL_222, upAct_222, upPolys_222) := topDesc_232
theorem upPath_223_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_223 = (upMP_223, upHP_223, upL_223, upAct_223, upPolys_223) := topDesc_233
theorem upPath_224_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_224 = (upMP_224, upHP_224, upL_224, upAct_224, upPolys_224) := topDesc_234
theorem upPath_225_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_225 = (upMP_225, upHP_225, upL_225, upAct_225, upPolys_225) := topDesc_142
theorem upPath_226_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_226 = (upMP_226, upHP_226, upL_226, upAct_226, upPolys_226) := topDesc_143
theorem upPath_227_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_227 = (upMP_227, upHP_227, upL_227, upAct_227, upPolys_227) := topDesc_359
theorem upPath_228_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_228 = (upMP_228, upHP_228, upL_228, upAct_228, upPolys_228) := topDesc_360
theorem upPath_229_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_229 = (upMP_229, upHP_229, upL_229, upAct_229, upPolys_229) := topDesc_361
theorem upPath_230_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_230 = (upMP_230, upHP_230, upL_230, upAct_230, upPolys_230) := topDesc_362
theorem upPath_231_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_231 = (upMP_231, upHP_231, upL_231, upAct_231, upPolys_231) := topDesc_145
theorem upPath_232_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_232 = (upMP_232, upHP_232, upL_232, upAct_232, upPolys_232) := topDesc_363
theorem upPath_233_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_233 = (upMP_233, upHP_233, upL_233, upAct_233, upPolys_233) := topDesc_364
theorem upPath_234_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_234 = (upMP_234, upHP_234, upL_234, upAct_234, upPolys_234) := topDesc_238
theorem upPath_235_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_235 = (upMP_235, upHP_235, upL_235, upAct_235, upPolys_235) := topDesc_239
theorem upPath_236_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_236 = (upMP_236, upHP_236, upL_236, upAct_236, upPolys_236) := topDesc_240
theorem upPath_237_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_237 = (upMP_237, upHP_237, upL_237, upAct_237, upPolys_237) := topDesc_148
theorem upPath_238_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_238 = (upMP_238, upHP_238, upL_238, upAct_238, upPolys_238) := topDesc_82
theorem upPath_239_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_239 = (upMP_239, upHP_239, upL_239, upAct_239, upPolys_239) := topDesc_241
theorem upPath_240_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_240 = (upMP_240, upHP_240, upL_240, upAct_240, upPolys_240) := topDesc_242
theorem upPath_241_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_241 = (upMP_241, upHP_241, upL_241, upAct_241, upPolys_241) := topDesc_150
theorem upPath_242_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_242 = (upMP_242, upHP_242, upL_242, upAct_242, upPolys_242) := topDesc_151
theorem upPath_243_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_243 = (upMP_243, upHP_243, upL_243, upAct_243, upPolys_243) := topDesc_152
theorem upPath_244_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_244 = (upMP_244, upHP_244, upL_244, upAct_244, upPolys_244) := topDesc_243
theorem upPath_245_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_245 = (upMP_245, upHP_245, upL_245, upAct_245, upPolys_245) := topDesc_244
theorem upPath_246_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_246 = (upMP_246, upHP_246, upL_246, upAct_246, upPolys_246) := topDesc_245
theorem upPath_247_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_247 = (upMP_247, upHP_247, upL_247, upAct_247, upPolys_247) := topDesc_246
theorem upPath_248_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_248 = (upMP_248, upHP_248, upL_248, upAct_248, upPolys_248) := topDesc_155
theorem upPath_249_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_249 = (upMP_249, upHP_249, upL_249, upAct_249, upPolys_249) := topDesc_156
theorem upPath_250_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_250 = (upMP_250, upHP_250, upL_250, upAct_250, upPolys_250) := topDesc_87
theorem upPath_251_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_251 = (upMP_251, upHP_251, upL_251, upAct_251, upPolys_251) := topDesc_88
theorem upPath_252_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_252 = (upMP_252, upHP_252, upL_252, upAct_252, upPolys_252) := topDesc_89
theorem upPath_253_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_253 = (upMP_253, upHP_253, upL_253, upAct_253, upPolys_253) := topDesc_90
theorem upPath_254_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_254 = (upMP_254, upHP_254, upL_254, upAct_254, upPolys_254) := topDesc_91
theorem upPath_255_eq : followUpperPanelPath getTree (Int.mul 4 SI, Int.mul 4 SI, localZero15, [0], certPolys) upPath_255 = (upMP_255, upHP_255, upL_255, upAct_255, upPolys_255) := topDesc_92

end Trace86.Cert
