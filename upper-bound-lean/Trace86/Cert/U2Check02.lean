module

public import Trace86.ComplexPotCore
public import Trace86.Cert.Tree
public import Trace86.Cert.U2Roots

@[expose] public section

namespace Trace86.Cert

open Trace86.ComplexPotCert

theorem u2Check_08_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_08 auxRoots_08 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_09_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_09 auxRoots_09 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_10_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_10 auxRoots_10 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_11_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_11 auxRoots_11 (Nat.pow 2 35) = true := by decide +kernel

end Trace86.Cert
