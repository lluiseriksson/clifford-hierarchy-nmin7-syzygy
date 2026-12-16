/-
  AuditAxioms.lean
  Verify that every theorem across all 4 modules depends ONLY on {propext, Quot.sound}
  (zero sorryAx, zero Classical.choice, zero Lean.ofReduceBool / native_decide).
-/

import CliffordNMin7

#print axioms CliffordNMin7.AddAbGroup.diag_clifford_gamma_fourTorsion
#print axioms CliffordNMin7.AddAbGroup.phase_quantization_basis
#print axioms CliffordNMin7.AddAbGroup.phase_quantization_step
#print axioms CliffordNMin7.AddAbGroup.phase_quantization_all_reachable
#print axioms CliffordNMin7.divPow2_iota_eq_wedge
#print axioms CliffordNMin7.wedge22_iota_eq
#print axioms CliffordNMin7.target_vv_block_vanishes
#print axioms CliffordNMin7.coboundary_lagrangian_isotropic
#print axioms CliffordNMin7.cartan_s1
#print axioms CliffordNMin7.cartan_s2
#print axioms CliffordNMin7.alt2_in_span_two_forms
#print axioms CliffordNMin7.exists_indep_basepoint_s2
#print axioms CliffordNMin7.vanishing_H_s1
#print axioms CliffordNMin7.vanishing_H_s2
#print axioms CliffordNMin7.vanishing_H_r3_s3
#print axioms CliffordNMin7.uv_block_rigidity_s1
#print axioms CliffordNMin7.uv_block_rigidity_s2
#print axioms CliffordNMin7.u7_star_verified_in_C3_not_SC
#print axioms CliffordNMin7.u7_beta_verified_in_C3_not_SC
#print axioms CliffordNMin7.u7_mixed_verified_in_C3_not_SC
#print axioms CliffordNMin7.u7_mixed_f4zero_verified_in_C3_not_SC
#print axioms CliffordNMin7.u7_star_conjugate_gottesman_mochon
#print axioms CliffordNMin7.klein_quadric_6_orbits
#print axioms CliffordNMin7.klein_chunk_A1_ok
#print axioms CliffordNMin7.klein_chunk_A2_ok
#print axioms CliffordNMin7.klein_chunk_A3_ok
#print axioms CliffordNMin7.klein_chunk_A4_ok
#print axioms CliffordNMin7.klein_chunk_B1_ok
#print axioms CliffordNMin7.klein_chunk_B2_ok
#print axioms CliffordNMin7.klein_chunk_C1_ok
#print axioms CliffordNMin7.klein_chunk_C2_ok
#print axioms CliffordNMin7.klein_chunk_D_ok
#print axioms CliffordNMin7.klein_1395_total_count
#print axioms CliffordNMin7.klein_1395_lagrangian_count
#print axioms CliffordNMin7.klein_1395_nonlagrangian_count
#print axioms CliffordNMin7.five_6qubit_lagrangians_verified
#print axioms CliffordNMin7.uv_block_rigidity_sym_r3_s3
#print axioms CliffordNMin7.uv_block_rigidity_sym_all_43_orbits
#print axioms CliffordNMin7.all_le6_covered_by_vanishing
#print axioms CliffordNMin7.n_min_eq_seven_certificate
