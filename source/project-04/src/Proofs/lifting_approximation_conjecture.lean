import Proofs.derivation_filtration
import Proofs.power_series_valuation_subring

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.injective_reindex_bounded_degree
open Set
theorem main_conjecture_implies_lifting_approximation (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) : derivation_approximation_framework.lifting_and_approximation_property := by
  intro k F K _ _ _ _ _ _ _ _ _ _ _ monotone_in_g_independence_valuation exponential_growth_bound_height_bound_thue_siegel _ U N ⟨σ, choice_I2_lower_bound, choice_alpha_exponential_bound, z, D, τ, ω, γ₀, ty, hω, f, hf, a0, extended_model⟩ β κ _ _ _ _ s y main_composite_result_from_isomorphism tb
  obtain ⟨Ω, L, S, h_algebra_instance_2, iL, algebra_map_to_quotient, h_period, h_house_bound_6, period_matrix_col1_2, h_periodic_2, h_period_matrix, period_matrix_col0, period_matrix_col1, alg_indep_gen, h_weight_vector, h_torsion_eq_zero, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero, O, φ, t, ξ, index_map_x, j, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result, hd_one_one, h12, h13, one_minus_s_sq, h_pow_le_3, pow_k_eq_16, apply_bound_lemma⟩ :=
    main_construction_transcendence_valuation (fg_top_transitive monotone_in_g_independence_valuation ty.fg) exponential_growth_bound_height_bound_thue_siegel ty.tb main_composite_result_from_isomorphism tb τ ty.const ((binomial_matrix_filtration_bounds_and_binomial_weights.1 k F ty.fg σ z D ty.totangent_space_structure).2 τ ty) ω fun i => (hω i).1
  refine ⟨Ω, L, S, σ, h_algebra_instance_2, iL, algebra_map_to_quotient, choice_I2_lower_bound, choice_alpha_exponential_bound, h_period, h_house_bound_6, period_matrix_col1_2, h_periodic_2, h_period_matrix, period_matrix_col0, period_matrix_col1, alg_indep_gen, h_weight_vector, h_torsion_eq_zero, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero, O, φ, t, z, ξ, index_map_x, j, MvPowerSeries.coeff γ₀ f,
    h1, ty.tb, h2, h3, h4, ⟨h5, h7.2.1, reduction_coordinate_height_dichotomy⟩, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result, hd_one_one, h12, h13, one_minus_s_sq, h_pow_le_3, pow_k_eq_16, a0, fun γ l => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, γ₀ = Finsupp.equivFunOnFinite.symm γ + δ := exists_add_of_le fun i => (l i).trans_eq (hω i).2.symm
  obtain ⟨_, ⟨n, u, c, hU, rfl⟩, m⟩ := val_tendsto_inf ω (MvPowerSeries.coeff γ₀ f) (poly_degree_bound_structure τ U) (by
    rintro _ ⟨n, u, c, hU, rfl⟩ i
    refine ⟨_, ⟨n, u, fun l => D i (c l), hU, rfl⟩, fun α => ?_⟩
    simp only [linear_combination_tau, map_sum, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, ty.shift_deriv, map_mul, map_add, map_natCast, map_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) δ (Finsupp.equivFunOnFinite.symm γ) ⟨f, hf, by
      rw [← hδ]
      exact ⟨⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]⟩, extended_model⟩⟩
  exact apply_bound_lemma U _ _ n u c hU m
end derivation_approximation_framework.injective_reindex_bounded_degree
