module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck06

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck10_s00 : checkTreeRange 55 5430 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck10_s01 : checkTreeRange 55 5485 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck10_s02 : checkTreeRange 55 5540 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck10_s03 : checkTreeRange 55 5595 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck10_s04 : checkTreeRange 55 5650 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck10_s05 : checkTreeRange 55 5705 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck10_s06 : checkTreeRange 55 5760 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck10_s07 : checkTreeRange 55 5815 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck10_s08 : checkTreeRange 55 5870 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck10_s09 : checkTreeRange 48 5925 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck10_ok : checkTreeRange 543 5430 = true := by
  have h := treeCheck10_s09
  have h := checkTreeRange_append 55 48 5870 treeCheck10_s08 h
  have h := checkTreeRange_append 55 103 5815 treeCheck10_s07 h
  have h := checkTreeRange_append 55 158 5760 treeCheck10_s06 h
  have h := checkTreeRange_append 55 213 5705 treeCheck10_s05 h
  have h := checkTreeRange_append 55 268 5650 treeCheck10_s04 h
  have h := checkTreeRange_append 55 323 5595 treeCheck10_s03 h
  have h := checkTreeRange_append 55 378 5540 treeCheck10_s02 h
  have h := checkTreeRange_append 55 433 5485 treeCheck10_s01 h
  have h := checkTreeRange_append 55 488 5430 treeCheck10_s00 h
  exact h

end Trace86.Cert
