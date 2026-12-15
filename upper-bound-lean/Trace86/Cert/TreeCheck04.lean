module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

theorem treeCheck04_ok : checkTreeRange 445 1780 = true := by decide +kernel

end Trace86.Cert
