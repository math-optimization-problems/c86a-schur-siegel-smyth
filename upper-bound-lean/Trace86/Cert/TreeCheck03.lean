module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

theorem treeCheck03_ok : checkTreeRange 445 1335 = true := by decide +kernel

end Trace86.Cert
