/-
Optimality certificates for shortest proofs (see `Lpl/SparseCert.lean` and the README).
They are a separate library because they are large: build them with `lake build LplCerts`.
The default `lake build` (and CI) checks only the main library `Lpl`.
-/
import LplCerts.DnElimCert
import LplCerts.DnIntroCert
import LplCerts.NegImpAny
import LplCerts.Syllogism
import LplCerts.Contrapose
import LplCerts.ImpNegImp
import LplCerts.ClaviusCert
import LplCerts.ImpCases
import LplCerts.Peirce
import LplCerts.PeirceChain
import LplCerts.Condensed
import LplCerts.Condensed23
import LplCerts.FOSearch.Swap
import LplCerts.FOSearch.Drinker
import LplCerts.FOSearch.Barber
import LplCerts.FOSearch.ExAll
