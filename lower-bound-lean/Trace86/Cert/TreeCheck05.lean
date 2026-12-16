module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck02

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck05_s00 : checkTreeRange 55 2715 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck05_s01 : checkTreeRange 55 2770 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck05_s02 : checkTreeRange 55 2825 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck05_s03 : checkTreeRange 55 2880 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck05_s04 : checkTreeRange 55 2935 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck05_s05 : checkTreeRange 55 2990 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck05_s06 : checkTreeRange 55 3045 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck05_s07 : checkTreeRange 55 3100 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck05_s08 : checkTreeRange 55 3155 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck05_s09 : checkTreeRange 48 3210 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck05_ok : checkTreeRange 543 2715 = true := by
  have h := treeCheck05_s09
  have h := checkTreeRange_append 55 48 3155 treeCheck05_s08 h
  have h := checkTreeRange_append 55 103 3100 treeCheck05_s07 h
  have h := checkTreeRange_append 55 158 3045 treeCheck05_s06 h
  have h := checkTreeRange_append 55 213 2990 treeCheck05_s05 h
  have h := checkTreeRange_append 55 268 2935 treeCheck05_s04 h
  have h := checkTreeRange_append 55 323 2880 treeCheck05_s03 h
  have h := checkTreeRange_append 55 378 2825 treeCheck05_s02 h
  have h := checkTreeRange_append 55 433 2770 treeCheck05_s01 h
  have h := checkTreeRange_append 55 488 2715 treeCheck05_s00 h
  exact h

end Trace86.Cert
