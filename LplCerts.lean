/-
Optimality certificates for shortest proofs (see `Lpl/DagCert.lean` and the README).
They are a separate library because they are large: build them with `lake build LplCerts`.
The default `lake build` (and CI) checks only the main library `Lpl`.
-/
import LplCerts.DnElimCert
import LplCerts.DnIntroCert
