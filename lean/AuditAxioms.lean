import RechtReUpperThreshold

/-!
# Zero-`Classical.choice` Axiom Audit for `RechtReUpperThreshold`

Every theorem below must depend ONLY on `{[], [propext], [propext, Quot.sound]}`:
ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`.
-/

#print axioms RechtReUpperThreshold.GInt.mul_conj_re
#print axioms RechtReUpperThreshold.GInt.mul_conj_im
#print axioms RechtReUpperThreshold.GInt.int_sq_nonneg
#print axioms RechtReUpperThreshold.GInt.normSq_nonneg
#print axioms RechtReUpperThreshold.Mat3G.scaledOuter_psd
#print axioms RechtReUpperThreshold.octMat_herm_and_sum
#print axioms RechtReUpperThreshold.octMat_all_psd
#print axioms RechtReUpperThreshold.oct_conference_involution_and_bargmann
#print axioms RechtReUpperThreshold.oct_all_levels_exact
#print axioms RechtReUpperThreshold.oct_dp_bridge_and_exact_720
#print axioms RechtReUpperThreshold.realify_add
#print axioms RechtReUpperThreshold.realify_scaleId
#print axioms RechtReUpperThreshold.realify_mul
#print axioms RechtReUpperThreshold.realify_herm_symm
#print axioms RechtReUpperThreshold.realify_quad_eq_complex
#print axioms RechtReUpperThreshold.real_oct_witness_complete
#print axioms RechtReUpperThreshold.fano_qr7_exact_kernel
#print axioms RechtReUpperThreshold.z8_013_exact_kernel
#print axioms RechtReUpperThreshold.transfer_rk_collective_identity
#print axioms RechtReUpperThreshold.transfer_11_det_trace
#print axioms RechtReUpperThreshold.galois_unit_scale_injective
#print axioms RechtReUpperThreshold.paley_gauss_qr7_qr11_difference_sets
#print axioms RechtReUpperThreshold.qr7_cyclic_covariance
#print axioms RechtReUpperThreshold.z8_cyclic_covariance
#print axioms RechtReUpperThreshold.super_threshold_ratios_beat_sn_constant
