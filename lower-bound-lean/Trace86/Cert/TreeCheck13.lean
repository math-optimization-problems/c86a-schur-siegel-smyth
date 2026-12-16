module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck09

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck13_s00 : checkTreeRange 55 7059 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck13_s01 : checkTreeRange 55 7114 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck13_s02 : checkTreeRange 55 7169 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck13_s03 : checkTreeRange 55 7224 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck13_s04 : checkTreeRange 55 7279 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck13_s05 : checkTreeRange 55 7334 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck13_s06 : checkTreeRange 55 7389 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck13_s07 : checkTreeRange 55 7444 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck13_s08 : checkTreeRange 55 7499 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck13_s09 : checkTreeRange 48 7554 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck13_ok : checkTreeRange 543 7059 = true := by
  have h := treeCheck13_s09
  have h := checkTreeRange_append 55 48 7499 treeCheck13_s08 h
  have h := checkTreeRange_append 55 103 7444 treeCheck13_s07 h
  have h := checkTreeRange_append 55 158 7389 treeCheck13_s06 h
  have h := checkTreeRange_append 55 213 7334 treeCheck13_s05 h
  have h := checkTreeRange_append 55 268 7279 treeCheck13_s04 h
  have h := checkTreeRange_append 55 323 7224 treeCheck13_s03 h
  have h := checkTreeRange_append 55 378 7169 treeCheck13_s02 h
  have h := checkTreeRange_append 55 433 7114 treeCheck13_s01 h
  have h := checkTreeRange_append 55 488 7059 treeCheck13_s00 h
  exact h

end Trace86.Cert
