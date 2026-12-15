module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

theorem treeCheck05_ok : checkTreeRange 445 2225 = true := by decide +kernel

end Trace86.Cert
