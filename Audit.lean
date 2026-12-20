import Torus
import Lean

/-! Audit theorem declarations with Lean's transitive axiom collector. -/
open Lean TorusProof TorusProof.Winding

#print TorusProof.diagonal
#print TorusProof.Winding.diagonal
#print TorusProof.Winding.degree
#print TorusProof.Winding.Profile
#print TorusProof.Winding.StandardProduct
#check torus_rigidity
#check torus_realization
#check torus_count_of_realizable
#check dense_diagonal_separate
#check circle_free_power_iff
#check projective_classification
#print axioms torus_rigidity
#print axioms torus_homotopy_iff
#print axioms torus_max_degree_iff
#print axioms torus_unital
#print axioms torus_quasigroup
#print axioms torus_partial_degrees
#print axioms diagonal_degree_spectrum
#print axioms torus_realization
#print axioms torus_count_of_realizable
#print axioms torus_exact_count
#print axioms torus_square_formula
#print axioms dense_diagonal_separate
#print axioms dense_diagonal_compact
#print axioms finite_diagonal_cycle
#print axioms circle_rigidity
#print axioms circle_unital
#print axioms circle_free_iff
#print axioms circle_free_dichotomy
#print axioms circle_free_power_iff
#print axioms fixed_point_free_counterexample
#print axioms projective_classification
#print axioms projective_nonuniqueness
#print axioms projective_associative
#print axioms Homogeneous.projective_square_formula
#print axioms Homogeneous.tangent_examples
#print axioms FiniteExample.exponent_criterion
#print axioms FiniteExample.compact_witness
#print axioms Sharpness.sharp_threshold
#print axioms scalingLimit_bound
#print axioms uniform_rescaledIterate
#print axioms scalingLimit_diagnostic
#print axioms scalingLimit_square_formula
#print axioms newman_verified
#print axioms parameters_verified
#print axioms separateCharacters_pw
#print axioms ballFixedPoint
#print axioms Homogeneous.tangent_diagonal_forces_law
#print axioms Homogeneous.fractional_rows_force_law

#print axioms Homogeneous.rational_inverse_criterion
#print axioms Homogeneous.rational_rows_unique
#print axioms Homogeneous.rational_rows_formula
#print axioms smooth_rigidity
#print axioms scalingLimit_injective_iff

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let mut total := 0
  let mut count := 0
  let mut files : Std.HashSet Name := {}
  for (n, info) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let some m := mods[i.toNat]? | continue
    if !(`Torus).isPrefixOf m then continue
    files := files.insert m
    total := total + 1
    if let .axiomInfo _ := info then throwError "New axiom {n}"
    unless info matches .thmInfo _ do continue
    count := count + 1
    let axs ← collectAxioms n
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Disallowed axiom {ax} in {n}"
  unless count > 0 do throwError "No project theorems found"
  logInfo m!"PASS. Scanned {total} declarations from {files.size} project modules. All {count} theorem declarations (including generated lemmas) passed the axiom allowlist."
