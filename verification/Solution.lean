import Audits
import Lean
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let pairs := [(`Frozen.transfer, ``ZR.nf_of_zfr),
                (`Frozen.shift, ``ZR.zfa_with_shift),
                (`Frozen.graph, ``RNF.nf_from_shift),
                (`Frozen.consistency, ``Transfer.conNF_of_conZFR),
                (`Frozen.expanded, ``Transfer.no_refutation_transfer),
                (`Frozen.finiteTransfer, ``Transfer.finite_contradiction_transfer),
                (`Frozen.plain, ``Plain.sentences),
                (`Frozen.scoped, ``CrossNF.sentences)]
  for (aliasName, original) in pairs do
    let .thmInfo t ← getConstInfo original | throwError "Expected a theorem"
    addDecl <| .thmDecl {
      name := aliasName
      levelParams := t.levelParams
      type := t.type
      value := .const original (t.levelParams.map Level.param)
    }
