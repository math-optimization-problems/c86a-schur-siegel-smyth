module

public import Trace86.ComplexPotCore
public import Trace86.Cert.Tree
public import Trace86.Cert.U2Roots

@[expose] public section

namespace Trace86.Cert

open Trace86.ComplexPotCert

theorem u2Check_12_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_12 auxRoots_12 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_13_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_13 auxRoots_13 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_14_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_14 auxRoots_14 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_15_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_15 auxRoots_15 (Nat.pow 2 35) = true := by decide +kernel

end Trace86.Cert
