module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck03

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck07_s00 : checkTreeRange 55 3801 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck07_s01 : checkTreeRange 55 3856 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck07_s02 : checkTreeRange 55 3911 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck07_s03 : checkTreeRange 55 3966 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck07_s04 : checkTreeRange 55 4021 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck07_s05 : checkTreeRange 55 4076 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck07_s06 : checkTreeRange 55 4131 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck07_s07 : checkTreeRange 55 4186 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck07_s08 : checkTreeRange 55 4241 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck07_s09 : checkTreeRange 48 4296 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck07_ok : checkTreeRange 543 3801 = true := by
  have h := treeCheck07_s09
  have h := checkTreeRange_append 55 48 4241 treeCheck07_s08 h
  have h := checkTreeRange_append 55 103 4186 treeCheck07_s07 h
  have h := checkTreeRange_append 55 158 4131 treeCheck07_s06 h
  have h := checkTreeRange_append 55 213 4076 treeCheck07_s05 h
  have h := checkTreeRange_append 55 268 4021 treeCheck07_s04 h
  have h := checkTreeRange_append 55 323 3966 treeCheck07_s03 h
  have h := checkTreeRange_append 55 378 3911 treeCheck07_s02 h
  have h := checkTreeRange_append 55 433 3856 treeCheck07_s01 h
  have h := checkTreeRange_append 55 488 3801 treeCheck07_s00 h
  exact h

end Trace86.Cert
