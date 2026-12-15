module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

theorem treeCheck07_ok : checkTreeRange 441 3115 = true := by decide +kernel

end Trace86.Cert
