import Proofs.degree_bound_constants

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework
open NumberField Polynomial _root_.multivariate_polynomial_homogeneous.heights_valuations_kahler

theorem establishes_opaque_relation_via_good_constant : good_constant_property cubic_bound_function_definition := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_det_norm_lower_bound hJt
  rw [← zero_add Q] at h_det_norm_lower_bound
  obtain ⟨moller_column_decomposition, hX1, hXD, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := main_height_bound_root_height_bound_homogenization a N d F hd G α β lam hD s t hst
  have hc1 := (combined_bound_dominates (heights_valuations_kahler.height_bound_formula_root_height_bound_homogenization
      (heights_valuations_kahler.composite_bound_param_root_height_bounds_3 heights_valuations_kahler.degree_bound_formula_root_height_bound_homogenization_3)
    heights_valuations_kahler.cubic_bound_function) (heights_valuations_kahler.combined_counting_function
        (heights_valuations_kahler.composite_degree_bound_root_height_bounds_3 heights_valuations_kahler.degree_bound_formula_root_height_bound_homogenization_3) heights_valuations_kahler.degree_bound_formula_root_height_bound_homogenization_2)
    (heights_valuations_kahler.degree_bound_formula_root_height_bounds_3_2 heights_valuations_kahler.degree_bound_formula_root_height_bound_homogenization_3) a N d 0 Q).2.2.2.1
  have hcR : (heights_valuations_kahler.height_bound_formula_root_height_bound_homogenization (heights_valuations_kahler.composite_bound_param_root_height_bounds_3 heights_valuations_kahler.degree_bound_formula_root_height_bound_homogenization_3)
      heights_valuations_kahler.cubic_bound_function a N d : ℝ) *
      height_bound_constant_root_height_bound_homogenization G α β lam < diophantine_approximation_height_bounds.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h_det_norm_lower_bound
  rcases aeval_homogeneous_scaling_span_integrality_transcendence with h_j_bound_2 | ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_2, m0, z, h_ring_2, h_nonvanishing, power_series_homogenized_eval, nonvanishing_persists, h_conjugation_transfer, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, preservation, h_preservation, hz,
    hlo, bound_monotone_exponent, hm0, norm_nonneg_z, height_zero_one_bound, hxz⟩
  · linarith
  obtain ⟨E₃, lie_adj_intertwining, obtain_e3_result, h_frobenius_result⟩ := irreducibility_criterion_extended a N d F hd index_type_b_index_type_construction α₁ β₁ h_aux_2 _
    (by positivity) h_ring_2 h_nonvanishing height_zero_one_bound power_series_homogenized_eval nonvanishing_persists h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  set c1 := heights_valuations_kahler.height_bound_formula_root_height_bound_homogenization (heights_valuations_kahler.composite_bound_param_root_height_bounds_3 heights_valuations_kahler.degree_bound_formula_root_height_bound_homogenization_3)
      heights_valuations_kahler.cubic_bound_function
  have hΛ : 0 ≤ (c1 a N d : ℝ) * height_bound_constant_root_height_bound_homogenization G α β lam := by positivity
  have h_z_ne_zero : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      diophantine_approximation_height_bounds.ht t + c1 a N d * height_bound_constant_root_height_bound_homogenization G α β lam := by simpa [heights_valuations_kahler.weight_vector_root_height_bound_homogenization] using hz 0
  have log_house_bound_6 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      diophantine_approximation_height_bounds.ht t + c1 a N d * height_bound_constant_root_height_bound_homogenization G α β lam := by simpa [heights_valuations_kahler.weight_vector_root_height_bound_homogenization] using hz 2
  obtain ⟨E, h_e_eq_zero, h_e_exists, h_log_bound_2, h_trunc_error_bound⟩ := main_witt_vector_diophantine_result a N d F hd index_type_b_index_type_construction m0 z E₃ _ _ hΛ
    (by linarith) lie_adj_intertwining h_ring_2 power_series_homogenized_eval preservation h_z_ne_zero log_house_bound_6 hm0 norm_nonneg_z height_zero_one_bound hxz fun q => (h_preservation q).2.2
  obtain ⟨h_pos_2, -, image_bound, one_minus_eps_commutes_with_ad, g_nonzero_tau, h_entropy_bound_7, h_eps_prop, comm_cond, rank_subset_le, h_mem_4, term_nwtnhz⟩ :=
    final_inequality_chain_root_height_bound_homogenization c1 (heights_valuations_kahler.combined_counting_function (heights_valuations_kahler.composite_degree_bound_root_height_bounds_3 heights_valuations_kahler.degree_bound_formula_root_height_bound_homogenization_3) heights_valuations_kahler.degree_bound_formula_root_height_bound_homogenization_2)
      (heights_valuations_kahler.degree_bound_formula_root_height_bounds_3_2 heights_valuations_kahler.degree_bound_formula_root_height_bound_homogenization_3) a N d 0 Q hD.a1 hD.N2 moller_column_decomposition _ _ _
          (negation_vector E) hX1 h_det_norm_lower_bound hlo bound_monotone_exponent
      (by linarith)
  have j_squared_eq_neg_one : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht t :=
    hJt.trans (le_mul_of_one_le_left ((Nat.cast_nonneg J₀).trans hJt)
      (by exact_mod_cast (by omega : 1 ≤ 10 * max a d)))
  generalize ((10 * max a d : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht t = J at *
  generalize (diophantine_approximation_height_bounds.ht t + c1 a N d * height_bound_constant_root_height_bound_homogenization G α β lam) / J = τ at *
  refine ⟨J, index_type_b_index_type_construction, m0, z, τ, E, j_squared_eq_neg_one, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans image_bound,
    g_nonzero_tau, fun l => ⟨?_, ?_⟩, fun i => ⟨(h_preservation i).1, fun m => ?_, (h_preservation i).2.2⟩, rank_subset_le, h_mem_4, h_e_eq_zero, term_nwtnhz,
    fun p _ σ h_mul_ne_zero hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(heights_valuations_kahler.weight_vector_root_height_bound_homogenization a l)) * h_entropy_bound_7)
  · fin_cases l <;> simp [heights_valuations_kahler.weight_vector_root_height_bound_homogenization] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((h_preservation i).2.1 m) (Nat.cast_nonneg Q)).trans one_minus_eps_commutes_with_ad
  · obtain ⟨h_first, h_sigma_prop, h_bound_18, hx', hm', h_alg_extension_eq⟩ := h_trunc_error_bound p σ h_mul_ne_zero
    exact ⟨_, _, _, h_first, h_frobenius_result p σ (fun h => h_mul_ne_zero (h.trans h_e_exists)) hkp, h_sigma_prop, h_bound_18, hx', hm', h_alg_extension_eq⟩

end multivariate_polynomial_homogeneous.counting_degree_bounds
