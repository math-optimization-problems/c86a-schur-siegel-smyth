module

public import Trace86.Cert.Tree
import Trace86.Cert.TreeCheck07

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck11_s00 : checkTreeRange 55 5973 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck11_s01 : checkTreeRange 55 6028 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck11_s02 : checkTreeRange 55 6083 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck11_s03 : checkTreeRange 55 6138 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck11_s04 : checkTreeRange 55 6193 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck11_s05 : checkTreeRange 55 6248 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck11_s06 : checkTreeRange 55 6303 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck11_s07 : checkTreeRange 55 6358 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck11_s08 : checkTreeRange 55 6413 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck11_s09 : checkTreeRange 48 6468 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck11_ok : checkTreeRange 543 5973 = true := by
  have h := treeCheck11_s09
  have h := checkTreeRange_append 55 48 6413 treeCheck11_s08 h
  have h := checkTreeRange_append 55 103 6358 treeCheck11_s07 h
  have h := checkTreeRange_append 55 158 6303 treeCheck11_s06 h
  have h := checkTreeRange_append 55 213 6248 treeCheck11_s05 h
  have h := checkTreeRange_append 55 268 6193 treeCheck11_s04 h
  have h := checkTreeRange_append 55 323 6138 treeCheck11_s03 h
  have h := checkTreeRange_append 55 378 6083 treeCheck11_s02 h
  have h := checkTreeRange_append 55 433 6028 treeCheck11_s01 h
  have h := checkTreeRange_append 55 488 5973 treeCheck11_s00 h
  exact h

end Trace86.Cert
