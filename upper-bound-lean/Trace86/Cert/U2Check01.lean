module

public import Trace86.ComplexPotCore
public import Trace86.Cert.Tree
public import Trace86.Cert.U2Roots

@[expose] public section

namespace Trace86.Cert

open Trace86.ComplexPotCert

theorem u2Check_04_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_04 auxRoots_04 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_05_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_05 auxRoots_05 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_06_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_06 auxRoots_06 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_07_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_07 auxRoots_07 (Nat.pow 2 35) = true := by decide +kernel

end Trace86.Cert
