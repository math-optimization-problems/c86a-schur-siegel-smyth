module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck11

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck15_s00 : checkTreeRange 55 8145 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck15_s01 : checkTreeRange 55 8200 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck15_s02 : checkTreeRange 55 8255 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck15_s03 : checkTreeRange 55 8310 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck15_s04 : checkTreeRange 55 8365 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck15_s05 : checkTreeRange 55 8420 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck15_s06 : checkTreeRange 55 8475 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck15_s07 : checkTreeRange 55 8530 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck15_s08 : checkTreeRange 55 8585 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck15_s09 : checkTreeRange 38 8640 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck15_ok : checkTreeRange 533 8145 = true := by
  have h := treeCheck15_s09
  have h := checkTreeRange_append 55 38 8585 treeCheck15_s08 h
  have h := checkTreeRange_append 55 93 8530 treeCheck15_s07 h
  have h := checkTreeRange_append 55 148 8475 treeCheck15_s06 h
  have h := checkTreeRange_append 55 203 8420 treeCheck15_s05 h
  have h := checkTreeRange_append 55 258 8365 treeCheck15_s04 h
  have h := checkTreeRange_append 55 313 8310 treeCheck15_s03 h
  have h := checkTreeRange_append 55 368 8255 treeCheck15_s02 h
  have h := checkTreeRange_append 55 423 8200 treeCheck15_s01 h
  have h := checkTreeRange_append 55 478 8145 treeCheck15_s00 h
  exact h

end Trace86.Cert
