module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck04

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck08_s00 : checkTreeRange 55 4344 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck08_s01 : checkTreeRange 55 4399 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck08_s02 : checkTreeRange 55 4454 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck08_s03 : checkTreeRange 55 4509 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck08_s04 : checkTreeRange 55 4564 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck08_s05 : checkTreeRange 55 4619 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck08_s06 : checkTreeRange 55 4674 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck08_s07 : checkTreeRange 55 4729 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck08_s08 : checkTreeRange 55 4784 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck08_s09 : checkTreeRange 48 4839 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck08_ok : checkTreeRange 543 4344 = true := by
  have h := treeCheck08_s09
  have h := checkTreeRange_append 55 48 4784 treeCheck08_s08 h
  have h := checkTreeRange_append 55 103 4729 treeCheck08_s07 h
  have h := checkTreeRange_append 55 158 4674 treeCheck08_s06 h
  have h := checkTreeRange_append 55 213 4619 treeCheck08_s05 h
  have h := checkTreeRange_append 55 268 4564 treeCheck08_s04 h
  have h := checkTreeRange_append 55 323 4509 treeCheck08_s03 h
  have h := checkTreeRange_append 55 378 4454 treeCheck08_s02 h
  have h := checkTreeRange_append 55 433 4399 treeCheck08_s01 h
  have h := checkTreeRange_append 55 488 4344 treeCheck08_s00 h
  exact h

end Trace86.Cert
