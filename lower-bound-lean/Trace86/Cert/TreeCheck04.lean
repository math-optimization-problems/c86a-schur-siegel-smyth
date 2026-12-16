module

public import Trace86.Cert.Tree
import Trace86.Cert.Panel01

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

theorem treeCheck04_s00 : checkTreeRange 55 2172 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck04_s01 : checkTreeRange 55 2227 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck04_s02 : checkTreeRange 55 2282 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck04_s03 : checkTreeRange 55 2337 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck04_s04 : checkTreeRange 55 2392 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck04_s05 : checkTreeRange 55 2447 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck04_s06 : checkTreeRange 55 2502 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck04_s07 : checkTreeRange 55 2557 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck04_s08 : checkTreeRange 55 2612 = true := checkTreeRangeStrict_ok (by decide +kernel)
theorem treeCheck04_s09 : checkTreeRange 48 2667 = true := checkTreeRangeStrict_ok (by decide +kernel)

theorem treeCheck04_ok : checkTreeRange 543 2172 = true := by
  have h := treeCheck04_s09
  have h := checkTreeRange_append 55 48 2612 treeCheck04_s08 h
  have h := checkTreeRange_append 55 103 2557 treeCheck04_s07 h
  have h := checkTreeRange_append 55 158 2502 treeCheck04_s06 h
  have h := checkTreeRange_append 55 213 2447 treeCheck04_s05 h
  have h := checkTreeRange_append 55 268 2392 treeCheck04_s04 h
  have h := checkTreeRange_append 55 323 2337 treeCheck04_s03 h
  have h := checkTreeRange_append 55 378 2282 treeCheck04_s02 h
  have h := checkTreeRange_append 55 433 2227 treeCheck04_s01 h
  have h := checkTreeRange_append 55 488 2172 treeCheck04_s00 h
  exact h

end Trace86.Cert
