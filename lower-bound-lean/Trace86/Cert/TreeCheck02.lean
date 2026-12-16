module

public import Trace86.Cert.Tree
import Trace86.Cert.Panel26

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck02_s00 : checkTreeRange 55 1086 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck02_s01 : checkTreeRange 55 1141 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck02_s02 : checkTreeRange 55 1196 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck02_s03 : checkTreeRange 55 1251 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck02_s04 : checkTreeRange 55 1306 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck02_s05 : checkTreeRange 55 1361 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck02_s06 : checkTreeRange 55 1416 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck02_s07 : checkTreeRange 55 1471 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck02_s08 : checkTreeRange 55 1526 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck02_s09 : checkTreeRange 48 1581 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck02_ok : checkTreeRange 543 1086 = true := by
  have h := treeCheck02_s09
  have h := checkTreeRange_append 55 48 1526 treeCheck02_s08 h
  have h := checkTreeRange_append 55 103 1471 treeCheck02_s07 h
  have h := checkTreeRange_append 55 158 1416 treeCheck02_s06 h
  have h := checkTreeRange_append 55 213 1361 treeCheck02_s05 h
  have h := checkTreeRange_append 55 268 1306 treeCheck02_s04 h
  have h := checkTreeRange_append 55 323 1251 treeCheck02_s03 h
  have h := checkTreeRange_append 55 378 1196 treeCheck02_s02 h
  have h := checkTreeRange_append 55 433 1141 treeCheck02_s01 h
  have h := checkTreeRange_append 55 488 1086 treeCheck02_s00 h
  exact h

end Trace86.Cert
