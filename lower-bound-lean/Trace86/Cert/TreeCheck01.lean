module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck12

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck01_s00 : checkTreeRange 55 543 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck01_s01 : checkTreeRange 55 598 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck01_s02 : checkTreeRange 55 653 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck01_s03 : checkTreeRange 55 708 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck01_s04 : checkTreeRange 55 763 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck01_s05 : checkTreeRange 55 818 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck01_s06 : checkTreeRange 55 873 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck01_s07 : checkTreeRange 55 928 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck01_s08 : checkTreeRange 55 983 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck01_s09 : checkTreeRange 48 1038 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck01_ok : checkTreeRange 543 543 = true := by
  have h := treeCheck01_s09
  have h := checkTreeRange_append 55 48 983 treeCheck01_s08 h
  have h := checkTreeRange_append 55 103 928 treeCheck01_s07 h
  have h := checkTreeRange_append 55 158 873 treeCheck01_s06 h
  have h := checkTreeRange_append 55 213 818 treeCheck01_s05 h
  have h := checkTreeRange_append 55 268 763 treeCheck01_s04 h
  have h := checkTreeRange_append 55 323 708 treeCheck01_s03 h
  have h := checkTreeRange_append 55 378 653 treeCheck01_s02 h
  have h := checkTreeRange_append 55 433 598 treeCheck01_s01 h
  have h := checkTreeRange_append 55 488 543 treeCheck01_s00 h
  exact h

end Trace86.Cert
