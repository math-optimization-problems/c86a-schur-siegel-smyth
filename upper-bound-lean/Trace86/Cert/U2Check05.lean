module

public import Trace86.ComplexPotCore
public import Trace86.Cert.Tree
public import Trace86.Cert.U2Roots

@[expose] public section

namespace Trace86.Cert

open Trace86.ComplexPotCert

theorem u2Check_20_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_20 auxRoots_20 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_21_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_21 auxRoots_21 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_22_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_22 auxRoots_22 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_23_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_23 auxRoots_23 (Nat.pow 2 35) = true := by decide +kernel

end Trace86.Cert
