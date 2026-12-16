module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck08

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck12_s00 : checkTreeRange 55 6516 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck12_s01 : checkTreeRange 55 6571 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck12_s02 : checkTreeRange 55 6626 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck12_s03 : checkTreeRange 55 6681 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck12_s04 : checkTreeRange 55 6736 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck12_s05 : checkTreeRange 55 6791 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck12_s06 : checkTreeRange 55 6846 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck12_s07 : checkTreeRange 55 6901 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck12_s08 : checkTreeRange 55 6956 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck12_s09 : checkTreeRange 48 7011 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck12_ok : checkTreeRange 543 6516 = true := by
  have h := treeCheck12_s09
  have h := checkTreeRange_append 55 48 6956 treeCheck12_s08 h
  have h := checkTreeRange_append 55 103 6901 treeCheck12_s07 h
  have h := checkTreeRange_append 55 158 6846 treeCheck12_s06 h
  have h := checkTreeRange_append 55 213 6791 treeCheck12_s05 h
  have h := checkTreeRange_append 55 268 6736 treeCheck12_s04 h
  have h := checkTreeRange_append 55 323 6681 treeCheck12_s03 h
  have h := checkTreeRange_append 55 378 6626 treeCheck12_s02 h
  have h := checkTreeRange_append 55 433 6571 treeCheck12_s01 h
  have h := checkTreeRange_append 55 488 6516 treeCheck12_s00 h
  exact h

end Trace86.Cert
