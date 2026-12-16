module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck05

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck09_s00 : checkTreeRange 55 4887 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck09_s01 : checkTreeRange 55 4942 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck09_s02 : checkTreeRange 55 4997 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck09_s03 : checkTreeRange 55 5052 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck09_s04 : checkTreeRange 55 5107 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck09_s05 : checkTreeRange 55 5162 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck09_s06 : checkTreeRange 55 5217 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck09_s07 : checkTreeRange 55 5272 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck09_s08 : checkTreeRange 55 5327 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck09_s09 : checkTreeRange 48 5382 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck09_ok : checkTreeRange 543 4887 = true := by
  have h := treeCheck09_s09
  have h := checkTreeRange_append 55 48 5327 treeCheck09_s08 h
  have h := checkTreeRange_append 55 103 5272 treeCheck09_s07 h
  have h := checkTreeRange_append 55 158 5217 treeCheck09_s06 h
  have h := checkTreeRange_append 55 213 5162 treeCheck09_s05 h
  have h := checkTreeRange_append 55 268 5107 treeCheck09_s04 h
  have h := checkTreeRange_append 55 323 5052 treeCheck09_s03 h
  have h := checkTreeRange_append 55 378 4997 treeCheck09_s02 h
  have h := checkTreeRange_append 55 433 4942 treeCheck09_s01 h
  have h := checkTreeRange_append 55 488 4887 treeCheck09_s00 h
  exact h

end Trace86.Cert
