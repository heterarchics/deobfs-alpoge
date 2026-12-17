module
public import Proofs.approximate_covering_bounds
public import Proofs.entropy_log_bound
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.sieve_decay_power_bounds

open spectral_character_approximation.Filter
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem power_inequality_from_1000th {a T : ℝ} (ha : 0 ≤ a) (h : a ^ 1000 ≤ T) : a ≤ T ^ (1 / 1000 : ℝ) := by
  calc a = (a ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem lower_bound_250_over_T (sc : sieve_parameter_context) (hT : 62500 ≤ sc.T) : 250 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hs : (250 : ℝ) ≤ Real.sqrt sc.T := by
    have := Real.abs_le_sqrt (show (250 : ℝ) ^ 2 ≤ sc.T by norm_num; linarith)
    rwa [abs_of_pos (by norm_num)] at this
  have homogeneous_submodule_as_span : 0 < Real.sqrt sc.T := by linarith
  have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : 250 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg valuation_subring_integral.le, ← Real.sqrt_eq_rpow, div_le_iff₀ valuation_subring_integral]
    have h_mul_le_26 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt valuation_subring_integral.le
    calc (250 : ℝ) ≤ Real.sqrt sc.T := hs
      _ = (Real.sqrt sc.T)⁻¹ * sc.T := by
        rw [eq_inv_mul_iff_mul_eq₀ homogeneous_submodule_as_span.ne']; exact h_mul_le_26
  exact h2.trans h1

theorem lower_bound_2_over_T_squared (sc : sieve_parameter_context) (hT : 100 ≤ sc.T) : 2 * (sc.T ^ 2)⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ sc.T⁻¹ := inv_nonneg.mpr valuation_subring_integral.le
  have h1 : sc.T ^ (-1 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have e : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
  rw [e]
  nlinarith

theorem log_inverse_bound_by_theta_squared {o a Θ : ℝ} (ho : 0 < o) (ha : 1 ≤ a) (hlo : Real.log o⁻¹ ≤ Θ)
    (a_bounded_by_theta : a ≤ Θ ^ 2 / 2) (hΘ : 100 ≤ Θ) : Real.log (o / a)⁻¹ ≤ Θ ^ 2 := by
  have ha0 : 0 < a := by linarith
  rw [inv_div, div_eq_mul_inv, Real.log_mul ha0.ne' (inv_pos.mpr ho).ne']
  have : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  nlinarith

theorem product_lower_bound_and_log_upper {A κ Θ : ℝ} {j C : ℕ} (hΘ : 100 ≤ Θ) (hA : 1 ≤ A) (inverse_in_a_prime : Real.log A ≤ Θ) (spectrum_map_comp : 1 ≤ C)
    (h_c_le_theta : (C : ℝ) ≤ Θ) (h_kappa_ge_one : 1 ≤ κ) (kappa_le_theta : κ ≤ Θ) (hj1 : 1 ≤ j) (h_j_le_theta : (j : ℝ) ≤ Θ) :
    1 ≤ A * (C : ℝ) ^ j * (κ * j) ^ C ∧ Real.log (3 * (A * (C : ℝ) ^ j * (κ * j) ^ C)) ≤ 4 * Θ ^ 3 := by
  have h_one_le_c_3 : (1 : ℝ) ≤ C := by exact_mod_cast spectrum_map_comp
  have h_ch_2 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have coeff_eq_x : 1 ≤ κ * j := one_le_mul_of_one_le_of_one_le h_kappa_ge_one h_ch_2
  have hP1 : 1 ≤ (C : ℝ) ^ j := one_le_pow₀ h_one_le_c_3
  have hP2 : 1 ≤ (κ * j) ^ C := one_le_pow₀ coeff_eq_x
  have h_sigma : 1 ≤ A * (C : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hA hP1
  refine ⟨one_le_mul_of_one_le_of_one_le h_sigma hP2, ?_⟩
  have n1 : A * (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos h_sigma).ne'
  have composite_ceil : (κ * j) ^ C ≠ 0 := (lt_of_lt_of_le one_pos hP2).ne'
  have degree_triple : A * (C : ℝ) ^ j * (κ * j) ^ C ≠ 0 := mul_ne_zero n1 composite_ceil
  have square_cubic_bound : A ≠ 0 := by linarith
  have triple_product_cubic_bound : (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  rw [Real.log_mul (by norm_num) degree_triple, Real.log_mul n1 composite_ceil, Real.log_mul square_cubic_bound triple_product_cubic_bound, Real.log_pow, Real.log_pow]
  have choice_H_pi_plus_terms_le_2T : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_c_bound : Real.log C ≤ Θ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_bound_44 : Real.log (κ * j) ≤ Θ ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < κ * j by linarith)
    have : κ * j ≤ Θ * Θ := mul_le_mul kappa_le_theta h_j_le_theta (by linarith) (by linarith)
    nlinarith
  have log_nonneg_13 : 0 ≤ Real.log C := Real.log_nonneg h_one_le_c_3
  have h_log_nonneg_27 : 0 ≤ Real.log (κ * j) := Real.log_nonneg coeff_eq_x
  have e1 : (j : ℝ) * Real.log C ≤ Θ * Θ := mul_le_mul h_j_le_theta h_c_bound log_nonneg_13 (by linarith)
  have e2 : (C : ℝ) * Real.log (κ * j) ≤ Θ * Θ ^ 2 := mul_le_mul h_c_le_theta h_log_bound_44 h_log_nonneg_27 (by linarith)
  have q_bracket_bound : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have pm_identity : Θ ≤ Θ ^ 3 := by nlinarith
  have ev_negation_identity : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have four_arg_typed_product : (2 : ℝ) ≤ Θ ^ 3 := by nlinarith
  linarith

theorem exists_close_point_with_property {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    (hinj : Function.Injective (lifted_eval 𝓔 N)) {pairwise_ord_bounded Θ δ : ℝ} (h1 : 1 ≤ pairwise_ord_bounded)
    (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (hΘ : 100 ≤ Θ) (h_card_le_m : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2)
    (l_eq_x : Real.log (3 * pairwise_ord_bounded) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (log_le_sub_one_2 : Real.log δ⁻¹ ≤ Θ ^ 2)
    (X : product_finite_type → lifted_state 𝓔 N) (hX : uniform_random_variable X) :
    ∃ u : w.A.M.F, step_function_threshold_probabilistic_independence_bounds u (Θ ^ 8) ∧ dist u (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ δ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have theta_cubed_bound : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have h_sigma_exists : 0 < σ := by linarith
  have hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H X ≤ σ ^ 2 := by
    have hb := spectral_character_approximation.Filter.injective_evaluation_entropy_bound.entropy_log_bound_injective_evaluation_entropy_bound hinj h1 hR X hX
    have h_last_bound_3 : 0 ≤ Real.log (3 * pairwise_ord_bounded) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * pairwise_ord_bounded) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul h_card_le_m l_eq_x h_last_bound_3 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have eval_rename_sum_inr_eq_aeval_map : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  obtain ⟨y, hy, h_directed, -⟩ := rational_approximation_of_family w.f_prime_additive (Z := X) hX.1 hσ1 hδ hδ1 hH
  refine ⟨y, hy.range.mono ?_, h_directed⟩
  have hL : Real.log (σ / δ) = Real.log σ + Real.log δ⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul h_sigma_exists.ne' (inv_pos.mpr hδ).ne']
  have h_main_agr_result : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_sigma_exists
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have reduction_coordinate_height_dichotomy : 0 ≤ Θ ^ 6 := by positivity
  calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 3) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 120 * Θ ^ 6 := by rw [hσ]; ring
    _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right (by nlinarith) reduction_coordinate_height_dichotomy
    _ = Θ ^ 8 := by ring

theorem exists_close_point_with_property_v2 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    (hinj : Function.Injective (lifted_eval 𝓔 N)) {pairwise_ord_bounded Θ δ : ℝ} (h1 : 1 ≤ pairwise_ord_bounded)
    (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (hΘ : 100 ≤ Θ) (hm1 : 1 ≤ m) (h_m_le_theta : (m : ℝ) ≤ Θ)
    (h_card_le_m : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2) (l_eq_x : Real.log (3 * pairwise_ord_bounded) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (log_le_sub_one_2 : Real.log δ⁻¹ ≤ Θ ^ 2) (v : option_int_type) (X : product_finite_type → lifted_state 𝓔 N) (hX : uniform_random_variable X) :
    ∃ u : w.A.M.F, step_function_threshold_probabilistic_independence_bounds u (Θ ^ 10) ∧ dist u ((make_filter_object (w := w) m v (lifted_eval 𝓔 N)).Y X) ≤ δ := by
  have h_mul_le_mul_6 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have theta_cubed_bound : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have h_sigma_exists : 0 < σ := by linarith
  have h_sigma_8 : (κ : ℝ) * (m + 1) * Real.log (3 * pairwise_ord_bounded) ≤ σ ^ 2 := by
    have h_last_bound_3 : 0 ≤ Real.log (3 * pairwise_ord_bounded) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * pairwise_ord_bounded) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul h_card_le_m l_eq_x h_last_bound_3 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have eval_rename_sum_inr_eq_aeval_map : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  have h_delta_nonneg_3 : 0 < δ / m := div_pos hδ hm0
  have delta_le_one_2 : δ / m ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have h := spectral_character_approximation.morphism_structure.covering_bound_from_injective_finset (w := w) hinj h1 hR v 1 hσ1 h_sigma_8 h_delta_nonneg_3 delta_le_one_2
  obtain ⟨u, hu, hd⟩ := h X hX
  have hL : Real.log (σ / (δ / m)) = Real.log σ + Real.log m + Real.log δ⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv, Real.log_mul (mul_pos h_sigma_exists hm0).ne' (inv_pos.mpr hδ).ne',
      Real.log_mul h_sigma_exists.ne' hm0.ne']
  have h_main_agr_result : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_sigma_exists
  have hlm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hA : 1 + Real.log (σ / (δ / m)) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ + Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have hr : ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m))))) ≤ Θ ^ 10 := by
    rw [NNReal.coe_one, one_mul]
    have ceiling_quotient_formula : 20 * σ * (1 + Real.log (σ / (δ / m))) ≤ 20 * σ * (3 * Θ ^ 3) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h_poly_coeff_nonneg : 0 ≤ 20 * σ * (1 + Real.log (σ / (δ / m))) := by
      have : 0 ≤ Real.log (σ / (δ / m)) := by
        rw [hL]
        have a1 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
        have a2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg h_mul_le_mul_6
        have a3 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ |>.mpr hδ1)
        linarith
      positivity
    have degree_formula_local_embedding_approximation : (m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m)))) ≤ Θ * (20 * σ * (3 * Θ ^ 3)) :=
      mul_le_mul h_m_le_theta ceiling_quotient_formula h_poly_coeff_nonneg (by linarith)
    have unit_shift_lemma : Θ * (20 * σ * (3 * Θ ^ 3)) = 120 * Θ ^ 7 := by rw [hσ]; ring
    have h7 : 0 ≤ Θ ^ 7 := by positivity
    have pair_four_eq_neg_2 : 120 * Θ ^ 7 ≤ Θ ^ 10 := by
      have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : Θ ^ 10 = Θ ^ 3 * Θ ^ 7 := by ring
      have h120 : (120 : ℝ) ≤ Θ ^ 3 := by nlinarith
      rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact mul_le_mul_of_nonneg_right h120 h7
    linarith
  refine ⟨u, hu.mono hr, ?_⟩
  change dist u ((1 : ℝ≥0) • (make_filter_object (w := w) m v (lifted_eval 𝓔 N)).Y X) ≤ ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (δ / m)) at hd
  have e : (m : ℝ) * (δ / m) = δ := by field_simp
  rw [one_smul, NNReal.coe_one, one_mul, e] at hd
  exact hd

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.sieve_decay_power_bounds

