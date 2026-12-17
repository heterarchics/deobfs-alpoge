import Proofs.height_generator_properties

namespace bounded_height_framework.reduced_basis_valuation.Height

open lattice_reduction_core
open scoped Classical NNReal

theorem height_implication_chain_3_holds : height_implication_chain_3 := by
  intro cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 co _ us L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB x
  obtain ⟨y, hy, residual_vector, growth_bound_member⟩ := us L S hB (M.sp x)
  obtain ⟨s, hs, h1, rfl⟩ := convolution_shift_identity_witt_vector_measure.surjective_cover L Ω F t ht hg X b S M hM hB 3 (by omega) y hy
  obtain ⟨g1, g2, galois_factor_multiplicative⟩ := bounded_integrality.gen cl instance_schmidt_bass_valuation_theory_3 co ht hg hM x (by omega) hs h1
  obtain ⟨v1, -, one_le_I1⟩ := (instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.1 (M.sp x)
  obtain ⟨h2, h3⟩ := hM.value _ _ g1
  have poly_f : M.scaled_reduction X (-1) (M.gen X (M.sp x)) (M.sp x).1 ≠ 0 := (hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one v1.le).1 v1
  have s0 := ((convolution_shift_identity_witt_vector_measure.skel L S).2.2.1 (M.sp x)).1
  have := witt_congruence_pair.valuation_nonzero_unit (h3 x (M.over_sp_valuation x)) ((valuation_subring_data_reduced_basis_valuation.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series _ cl
    (g2 ▸ mul_ne_zero residual_vector (zpow_ne_zero _ poly_f)) h2).2 (by
      rw [valuation_subring_data_reduced_basis_valuation.valuation_div_subtracts _ cl.valuation_log_index_multiplicative_height_valuation_decompositio poly_f s0] at one_le_I1
      rw [cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ residual_vector (pow_ne_zero _ s0), valuation_subring_data_reduced_basis_valuation.valuation_nat_pow_scales _ cl.valuation_log_index_multiplicative_height_valuation_decompositio s0] at growth_bound_member
      rw [g2, cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ residual_vector (zpow_ne_zero _ poly_f), valuation_subring_data_reduced_basis_valuation.valuation_int_pow_scales _ cl.valuation_log_index_multiplicative_height_valuation_decompositio poly_f]
      push_cast at growth_bound_member
      omega))
  rw [(co Ω F X x _ (x.valuation_uniformizer_val cl.h_val_surjective)).2.2.2.2.2.2.1 _ (g1.1 x (M.over_sp_valuation x)),
    (galois_factor_multiplicative 0 (by simpa using (frame_R_characterization cl).1 hs x)).2, map_mul, map_zpow₀, zpow_ofNat] at this
  exact ⟨s, hs, h1, this⟩

end bounded_height_framework.reduced_basis_valuation.Height
