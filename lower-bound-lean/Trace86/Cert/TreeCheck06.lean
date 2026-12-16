module

public import Trace86.Cert.Tree
import Trace86.Cert.Panel41

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck06_s00 : checkTreeRange 55 3258 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck06_s01 : checkTreeRange 55 3313 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck06_s02 : checkTreeRange 55 3368 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck06_s03 : checkTreeRange 55 3423 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck06_s04 : checkTreeRange 55 3478 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck06_s05 : checkTreeRange 55 3533 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck06_s06 : checkTreeRange 55 3588 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck06_s07 : checkTreeRange 55 3643 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck06_s08 : checkTreeRange 55 3698 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck06_s09 : checkTreeRange 48 3753 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck06_ok : checkTreeRange 543 3258 = true := by
  have h := treeCheck06_s09
  have h := checkTreeRange_append 55 48 3698 treeCheck06_s08 h
  have h := checkTreeRange_append 55 103 3643 treeCheck06_s07 h
  have h := checkTreeRange_append 55 158 3588 treeCheck06_s06 h
  have h := checkTreeRange_append 55 213 3533 treeCheck06_s05 h
  have h := checkTreeRange_append 55 268 3478 treeCheck06_s04 h
  have h := checkTreeRange_append 55 323 3423 treeCheck06_s03 h
  have h := checkTreeRange_append 55 378 3368 treeCheck06_s02 h
  have h := checkTreeRange_append 55 433 3313 treeCheck06_s01 h
  have h := checkTreeRange_append 55 488 3258 treeCheck06_s00 h
  exact h

end Trace86.Cert
