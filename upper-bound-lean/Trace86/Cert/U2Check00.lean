module

public import Trace86.ComplexPotCore
public import Trace86.Cert.Tree
public import Trace86.Cert.U2Roots

@[expose] public section

namespace Trace86.Cert

open Trace86.ComplexPotCert

theorem u2Check_00_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_00 auxRoots_00 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_01_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_01 auxRoots_01 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_02_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_02 auxRoots_02 (Nat.pow 2 35) = true := by decide +kernel
theorem u2Check_03_ok : checkPolyU2 getTree getKnot getHeight getSlope 32 0 auxCs_03 auxRoots_03 (Nat.pow 2 35) = true := by decide +kernel

end Trace86.Cert
