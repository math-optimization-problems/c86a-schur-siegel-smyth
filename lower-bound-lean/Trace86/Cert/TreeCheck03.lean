module

public import Trace86.Cert.Tree
import Trace86.Cert.Panel20

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck03_s00 : checkTreeRange 55 1629 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck03_s01 : checkTreeRange 55 1684 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck03_s02 : checkTreeRange 55 1739 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck03_s03 : checkTreeRange 55 1794 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck03_s04 : checkTreeRange 55 1849 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck03_s05 : checkTreeRange 55 1904 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck03_s06 : checkTreeRange 55 1959 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck03_s07 : checkTreeRange 55 2014 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck03_s08 : checkTreeRange 55 2069 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck03_s09 : checkTreeRange 48 2124 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck03_ok : checkTreeRange 543 1629 = true := by
  have h := treeCheck03_s09
  have h := checkTreeRange_append 55 48 2069 treeCheck03_s08 h
  have h := checkTreeRange_append 55 103 2014 treeCheck03_s07 h
  have h := checkTreeRange_append 55 158 1959 treeCheck03_s06 h
  have h := checkTreeRange_append 55 213 1904 treeCheck03_s05 h
  have h := checkTreeRange_append 55 268 1849 treeCheck03_s04 h
  have h := checkTreeRange_append 55 323 1794 treeCheck03_s03 h
  have h := checkTreeRange_append 55 378 1739 treeCheck03_s02 h
  have h := checkTreeRange_append 55 433 1684 treeCheck03_s01 h
  have h := checkTreeRange_append 55 488 1629 treeCheck03_s00 h
  exact h

end Trace86.Cert
