import Lean
import Domino32

open Lean Elab Command

#print axioms Domino32.kotani_witness
#print axioms Domino32.three_row_fibonacci
#print axioms Domino32.short_side_le_3_32_ne_2000
#print axioms Domino32.pillar2_low_edge_ne_2000
#print axioms Domino32.no32_of_pillar4
#print axioms Domino32.no_below_34_of_pillar4

-- Check each public theorem in the Domino32 namespace. Only the three
-- standard logical axioms are permitted; any other dependency is rejected.
elab "audit_phase_c_strict" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems := 0
  for (name, _) in env.constants.toList do
    let privateName := (name.toString.splitOn "_private.Domino32.").length > 1
    if (`Domino32).isPrefixOf name || privateName then
      match Lean.getOriginalConstKind? env name with
      | some .thm =>
        let axs ← Lean.collectAxioms name
        for ax in axs do
          unless allowed.contains ax do
            throwError "Forbidden dependency {ax} in theorem {name}"
        theorems := theorems + 1
      | _ => pure ()
  logInfo m!"PHASE_C_STRICT_AUDIT theorems={theorems} forbidden=0"

audit_phase_c_strict
