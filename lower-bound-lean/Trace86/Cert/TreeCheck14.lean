module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck10

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck14_s00 : checkTreeRange 55 7602 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck14_s01 : checkTreeRange 55 7657 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck14_s02 : checkTreeRange 55 7712 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck14_s03 : checkTreeRange 55 7767 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck14_s04 : checkTreeRange 55 7822 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck14_s05 : checkTreeRange 55 7877 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck14_s06 : checkTreeRange 55 7932 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck14_s07 : checkTreeRange 55 7987 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck14_s08 : checkTreeRange 55 8042 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck14_s09 : checkTreeRange 48 8097 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck14_ok : checkTreeRange 543 7602 = true := by
  have h := treeCheck14_s09
  have h := checkTreeRange_append 55 48 8042 treeCheck14_s08 h
  have h := checkTreeRange_append 55 103 7987 treeCheck14_s07 h
  have h := checkTreeRange_append 55 158 7932 treeCheck14_s06 h
  have h := checkTreeRange_append 55 213 7877 treeCheck14_s05 h
  have h := checkTreeRange_append 55 268 7822 treeCheck14_s04 h
  have h := checkTreeRange_append 55 323 7767 treeCheck14_s03 h
  have h := checkTreeRange_append 55 378 7712 treeCheck14_s02 h
  have h := checkTreeRange_append 55 433 7657 treeCheck14_s01 h
  have h := checkTreeRange_append 55 488 7602 treeCheck14_s00 h
  exact h

end Trace86.Cert
