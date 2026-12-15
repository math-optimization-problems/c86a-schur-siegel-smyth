module

public import Trace86.ComplexPotCore
public import Trace86.Cert.Tree
public import Trace86.Cert.U2Roots

@[expose] public section

namespace Trace86.Cert

open Trace86.ComplexPotCert

theorem u2Check_16_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_16 auxRoots_16 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_17_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_17 auxRoots_17 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_18_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_18 auxRoots_18 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_19_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_19 auxRoots_19 (Nat.pow 2 35) = true := by decide +kernel

end Trace86.Cert
