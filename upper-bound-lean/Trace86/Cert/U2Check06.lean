module

public import Trace86.ComplexPotCore
public import Trace86.Cert.Tree
public import Trace86.Cert.U2Roots

@[expose] public section

namespace Trace86.Cert

open Trace86.ComplexPotCert

theorem u2Check_24_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_24 auxRoots_24 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_25_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_25 auxRoots_25 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_26_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_26 auxRoots_26 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_27_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_27 auxRoots_27 (Nat.pow 2 35) = true := by decide +kernel

end Trace86.Cert
