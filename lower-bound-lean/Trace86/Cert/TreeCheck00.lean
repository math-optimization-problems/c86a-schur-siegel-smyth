module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck13

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck00_s00 : checkTreeRange 55 0 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck00_s01 : checkTreeRange 55 55 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck00_s02 : checkTreeRange 55 110 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck00_s03 : checkTreeRange 55 165 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck00_s04 : checkTreeRange 55 220 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck00_s05 : checkTreeRange 55 275 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck00_s06 : checkTreeRange 55 330 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck00_s07 : checkTreeRange 55 385 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck00_s08 : checkTreeRange 55 440 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck00_s09 : checkTreeRange 48 495 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck00_ok : checkTreeRange 543 0 = true := by
  have h := treeCheck00_s09
  have h := checkTreeRange_append 55 48 440 treeCheck00_s08 h
  have h := checkTreeRange_append 55 103 385 treeCheck00_s07 h
  have h := checkTreeRange_append 55 158 330 treeCheck00_s06 h
  have h := checkTreeRange_append 55 213 275 treeCheck00_s05 h
  have h := checkTreeRange_append 55 268 220 treeCheck00_s04 h
  have h := checkTreeRange_append 55 323 165 treeCheck00_s03 h
  have h := checkTreeRange_append 55 378 110 treeCheck00_s02 h
  have h := checkTreeRange_append 55 433 55 treeCheck00_s01 h
  have h := checkTreeRange_append 55 488 0 treeCheck00_s00 h
  exact h

end Trace86.Cert
