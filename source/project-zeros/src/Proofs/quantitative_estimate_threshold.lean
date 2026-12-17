module

public import Proofs.lattice_encoding_bounds
public import Proofs.entropy_distance_bounds_4
public import Proofs.multi_point_approximation
public import Proofs.mgf_diophantine_transfer
public import Proofs.fiber_variance_encoding
public import Proofs.cardinality_log_bound_3
public import Proofs.height_scaling_bounds
public import Proofs.polynomial_power_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

set_option maxHeartbeats 800000 in
theorem rat_integral_def (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 cs : ℕ, ∃ C : ℕ, ∀ consistency_on_inl : ℕ, ∃ c : ℕ, ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context)
    (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N], ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), bounded_injective_encoding algebraic_height_bounds_3 𝓔 N → (R : ℝ) ≤ base_height_threshold h * Θ ^ consistency_on_inl →
      shift_invariance_bounds (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) (Θ ^ (consistency_on_inl + C))
        (C * base_height_threshold h * m ^ 2 * (κ * (m + 1) * (Real.log N + C * m + C * Real.log (κ * m))) + sc.T ^ c)
        (sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨galois_orbit_finiteness_2, poly_degree_ge_one, hf⟩ := fiber_variance_encoding.uniform_constant_exists_fiber_variance_encoding
  obtain ⟨orbit_closure_and_subspace_codimension, height_scaling, hu⟩ := sieve_construction_estimates.height_scaling_covering_bounds.main_covering_existence_height_scaling_covering_bounds
  refine ⟨0, fun ce _ algebraic_height_bounds_3 _ => ⟨⌈galois_orbit_finiteness_2⌉₊ + 18 * ⌈orbit_closure_and_subspace_codimension⌉₊ + algebraic_height_bounds_3 + 20, fun consistency_on_inl => ⟨consistency_on_inl + 1300, ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS 𝓔 h_empty hR
  have cone_element_from_finset : ((⌈galois_orbit_finiteness_2⌉₊ + 18 * ⌈orbit_closure_and_subspace_codimension⌉₊ + algebraic_height_bounds_3 + 20 : ℕ) : ℝ) = (⌈galois_orbit_finiteness_2⌉₊ : ℝ) + 18 * (⌈orbit_closure_and_subspace_codimension⌉₊ : ℝ) + algebraic_height_bounds_3 + 20 := by
    push_cast; ring
  have h_poly_ne_zero : galois_orbit_finiteness_2 ≤ (⌈galois_orbit_finiteness_2⌉₊ : ℝ) := Nat.le_ceil galois_orbit_finiteness_2
  have le_ceil_bound : orbit_closure_and_subspace_codimension ≤ (⌈orbit_closure_and_subspace_codimension⌉₊ : ℝ) := Nat.le_ceil orbit_closure_and_subspace_codimension
  have hn1 : (0 : ℝ) ≤ (⌈galois_orbit_finiteness_2⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (⌈orbit_closure_and_subspace_codimension⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ (algebraic_height_bounds_3 : ℝ) := Nat.cast_nonneg _
  have h_c_le_theta := hS.c_le_theta
  rw [cone_element_from_finset] at h_c_le_theta
  have degree_height_bound : galois_orbit_finiteness_2 ≤ Θ := by linarith
  have param_le_theta_2 : 18 * orbit_closure_and_subspace_codimension ≤ Θ := by linarith
  have h_elem_bound : (algebraic_height_bounds_3 : ℝ) + 2 ≤ Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have theta_pow_le_u : ∀ k : ℕ, k ≤ consistency_on_inl + 1300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_defect_lower_bound hk).trans hS.theta_c_le_t
  have factorial_degree_bound : ∀ k : ℕ, k ≤ consistency_on_inl + 1300 → sc.T ^ k ≤ sc.T ^ (consistency_on_inl + 1300) := fun k hk =>
    pow_le_pow_right₀ analytic_approx hk
  have height_product_bound : sc.T ≤ h := (show sc.T ≤ sc.T ^ (consistency_on_inl + 1300) by simpa using factorial_degree_bound 1 (by omega)).trans hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have norm_le_one_2 : (1 : ℝ) ≤ h := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_log_bound_51 : Real.log (h * sc.T) ≤ Θ := hS.log_scale_bound
  have log_nonneg_12 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg one_le_ht
  have h_u_exists : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2)) h_log_bound_51
  have h_lt_ne_zero : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by simpa using theta_pow_le_u 1 (by omega)
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T := theta_pow_le_u 2 (by omega)
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T := theta_pow_le_u 3 (by omega)
  have h_sum_le_sc_t : 5 + Θ ≤ sc.T := by
    have a : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_cast_nonneg_4.le
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have theta_pow_le_sc : Θ ^ 5 ≤ sc.T := theta_pow_le_u 5 (by omega)
  have t_plus_s1_ne : (10 : ℝ) ^ 10 ≤ sc.T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    norm_num at this ⊢; linarith
  have hϖ : (base_height_threshold h : ℝ) = 2 / 5 * h := by
    rw [base_height_threshold, Real.coe_toNNReal _ (by positivity)]
  have deficiency_eq_one : (1 : ℝ≥0) ≤ base_height_threshold h := by
    rw [← NNReal.coe_le_coe, hϖ]; push_cast; linarith
  have h_base_height_ge_one : (1 : ℝ) ≤ base_height_threshold h := by exact_mod_cast deficiency_eq_one
  have h_varpi_ne_zero : (0 : ℝ) < base_height_threshold h := by linarith
  have varpi_le_h : (base_height_threshold h : ℝ) ≤ h := by rw [hϖ]; linarith
  have inverse_not_in_open : 1 / (base_height_threshold h : ℝ) ≤ 3 * sc.T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_varpi_ne_zero valuation_subring_integral, hϖ]; linarith
  have h_inv_height_le_one : 1 / (base_height_threshold h : ℝ) ≤ 1 := by rw [div_le_one h_varpi_ne_zero]; exact h_base_height_ge_one
  have h_sc_bound_2 : sc.T ≤ 3 * (base_height_threshold h : ℝ) := by rw [hϖ]; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_m_le_theta : (m : ℝ) ≤ Θ := hS.m_le_theta
  have kappa_le_theta : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_2
  have kappa_ge_one : 1 ≤ κ := by
    have hε := hS.ε_pos
    have h_epsilon_eq_inv : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.epsilon_upper_bound_one_over_hundred]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h_epsilon_eq_inv
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.kappa_threshold]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by exact_mod_cast kappa_ge_one
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_mem_cast : Real.log N ≤ Θ := hS.lattice_norm_exp_bound
  have h_lambda_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_one_le_kappa_m : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le h_kappa_ge_one hm1
  have h_log_nonneg_33 : 0 ≤ Real.log (κ * m) := Real.log_nonneg h_one_le_kappa_m
  have log_kappa_m_bound : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : (κ : ℝ) * m ≤ Θ * Θ := mul_le_mul kappa_le_theta h_m_le_theta (by linarith) (by linarith)
    have e : Θ ^ 2 = Θ * Θ := sq Θ
    linarith
  have cubic_bound_result := polynomial_power_bounds.cubic_polynomial_bound_polynomial_power_bounds hΘ hn3 h_elem_bound hm1 h_m_le_theta h_kappa_ge_one kappa_le_theta h_lambda_nonneg h_mem_cast h_log_nonneg_33 log_kappa_m_bound
  have h_nonneg_cont : 0 ≤ (κ : ℝ) * (m + 1) * (Real.log N + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) := by
    have a1 := mul_nonneg (by positivity : (0 : ℝ) ≤ (algebraic_height_bounds_3 : ℝ) + 2) h_log_nonneg_33
    have a2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (algebraic_height_bounds_3 : ℝ) + 2) (by positivity : (0 : ℝ) ≤ (m : ℝ))
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨σ, sigma_threshold⟩ : ∃ σ : ℝ, σ = Real.sqrt
      ((κ : ℝ) * (m + 1) * (Real.log N + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) + 1) := ⟨_, rfl⟩
  have h_sigma_sq_eq : σ ^ 2 =
      (κ : ℝ) * (m + 1) * (Real.log N + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) + 1 := by
    rw [sigma_threshold]; exact Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [sigma_threshold]; simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      (κ : ℝ) * (m + 1) * (Real.log N + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) + 1)
  have h_sigma_theta_unit : σ ≤ Θ ^ 3 := by
    rw [sigma_threshold]
    calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt cubic_bound_result
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  have threshold_x : σ ≤ sc.T := h_sigma_theta_unit.trans theta_cubed_bound
  have h_linarith_bound : σ ≤ sc.T ^ 2 := threshold_x.trans (le_self_pow₀ analytic_approx (by norm_num))
  have hcard : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ σ ^ 2 := by
    rw [h_sigma_sq_eq]
    have := cardinality_log_upper_bound.log_card_fiber_bound algebraic_height_bounds_3 𝓔 N hS.m_pos kappa_ge_one h_empty
    linarith
  have log_ratio_nonneg_3 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 analytic_approx)
  have log_ratio_bound_4 : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * sc.T) ≤ Real.log (sc.T * sc.T) :=
      Real.log_le_log (mul_pos (by linarith) valuation_subring_integral) (mul_le_mul_of_nonneg_right threshold_x valuation_subring_integral.le)
    have h2 : Real.log (sc.T * sc.T) = Real.log sc.T + Real.log sc.T := Real.log_mul valuation_subring_integral.ne' valuation_subring_integral.ne'
    linarith
  have sieve_card_bound : parameter_constraints_predicate_height_bounds ((h * sc.T) ^ 9) (sc.T ^ 2) sc.T⁻¹ :=
    polynomial_power_bounds.beta_T_bounds t_plus_s1_ne height_product_bound ⟨sc.ω, (pow_le_pow_right₀ one_le_ht (by omega)).trans hS.transcendental_adjoin_dedekind_finite.scale_bound⟩
  have index_membership : galois_orbit_finiteness_2 * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) := mul_le_mul degree_height_bound (by linarith) (by positivity) (by linarith)
  have h_c_nonneg : 0 ≤ galois_orbit_finiteness_2 * ((m : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  have denominator_bound : galois_orbit_finiteness_2 * ((m : ℝ) + 1) ≤ 2 * Θ ^ 2 := by linarith [show Θ * (2 * Θ) = 2 * Θ ^ 2 by ring]
  obtain ⟨monic_poly_invertibility_envelope, h_last_component_23⟩ : ∃ monic_poly_invertibility_envelope : ℝ, monic_poly_invertibility_envelope = galois_orbit_finiteness_2 * (m + 1) * σ * (1 + Real.log (σ / sc.T⁻¹)) := ⟨_, rfl⟩
  obtain ⟨h_structure, h_degree_bound_35⟩ : ∃ h_structure : ℝ, h_structure = galois_orbit_finiteness_2 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := ⟨_, rfl⟩
  obtain ⟨label_set, h_label_set⟩ : ∃ label_set : ℝ, label_set = galois_orbit_finiteness_2 * (m + 1) * sc.T⁻¹ := ⟨_, rfl⟩
  have h_nonneg_ratio_3 : 0 ≤ monic_poly_invertibility_envelope := by
    rw [h_last_component_23]; exact mul_nonneg (mul_nonneg h_c_nonneg (by linarith)) (by linarith)
  have h_witness_12 : monic_poly_invertibility_envelope ≤ Θ ^ 7 := by
    rw [h_last_component_23]; exact polynomial_power_bounds.product_bound_theta_seventh hΘ h_c_nonneg denominator_bound (by linarith) h_sigma_theta_unit log_ratio_nonneg_3 log_ratio_bound_4
  have h_large_prime : Real.log ((h * sc.T) ^ 9) = 9 * Real.log (h * sc.T) := by
    rw [Real.log_pow]; push_cast; ring
  have h_log_s_nonneg : 0 ≤ Real.log ((h * sc.T) ^ 9) := by rw [h_large_prime]; linarith
  have h_sub_ne_zero : 9 * Real.log (h * sc.T) ≤ sc.T := by
    have : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have c6_norm_bound : (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) ≤ sc.T ^ 13 := by
    rw [h_large_prime]
    have e : (sc.T ^ 2) ^ 6 = sc.T ^ 12 := by ring
    rw [e]
    calc sc.T ^ 12 * (9 * Real.log (h * sc.T)) ≤ sc.T ^ 12 * sc.T :=
          mul_le_mul_of_nonneg_left h_sub_ne_zero (by positivity)
      _ = sc.T ^ 13 := by ring
  have s_pow_le_l : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := mul_nonneg (by positivity) h_log_s_nonneg
  have h_degree_tower : galois_orbit_finiteness_2 * ((m : ℝ) + 1) ≤ sc.T := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have a : 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show Θ * Θ ^ 2 = Θ ^ 3 by ring]
    linarith
  have h_frame_derivative : 0 ≤ h_structure := by
    rw [h_degree_bound_35, mul_assoc]; exact mul_nonneg h_c_nonneg s_pow_le_l
  have hDz : h_structure ≤ sc.T ^ 14 := by
    rw [h_degree_bound_35]
    calc galois_orbit_finiteness_2 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)
        = (galois_orbit_finiteness_2 * (m + 1)) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
      _ ≤ sc.T * sc.T ^ 13 := mul_le_mul h_degree_tower c6_norm_bound s_pow_le_l (by positivity)
      _ = sc.T ^ 14 := by ring
  have inv_pos_bound : 0 < sc.T⁻¹ := inv_pos.mpr valuation_subring_integral
  have h_inv_t_le_one_2 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ analytic_approx
  have h_o_nonneg_2 : 0 ≤ label_set := by rw [h_label_set]; exact mul_nonneg h_c_nonneg inv_pos_bound.le
  have h_label_bound : label_set ≤ 1 := by
    rw [h_label_set]
    calc galois_orbit_finiteness_2 * (m + 1) * sc.T⁻¹ ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_right h_degree_tower inv_pos_bound.le
      _ = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have ht_pow_bound : 10 * (h * sc.T ^ 16) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := polynomial_power_bounds.scaled_power_inequality_polynomial_power_bounds t_plus_s1_ne height_product_bound
  have h_sixteen_le_t : sc.T ^ 14 ≤ 10 * (h * sc.T ^ 16) :=
    (pow_le_pow_right₀ analytic_approx (by norm_num : 14 ≤ 16)).trans
      ((le_mul_of_one_le_left (by positivity) norm_le_one_2).trans
        (le_mul_of_one_le_left (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le (by positivity)) (by norm_num)))
  have hfl : ∀ v : cone_evaluation_bounds.option_int_type, shift_invariance_bounds (make_filter_object (w := w) m v (lifted_eval 𝓔 N)) monic_poly_invertibility_envelope h_structure label_set ∧
      y_common_value (make_filter_object (w := w) m v (lifted_eval 𝓔 N)) ≤ m * σ := by
    intro v
    rw [h_last_component_23, h_degree_bound_35, h_label_set]
    refine hf w sieve_card_bound v (lifted_eval 𝓔 N) σ hσ1 h_linarith_bound hcard ?_ ?_
    · rw [← h_last_component_23]; exact h_witness_12.trans ((theta_pow_le_u 7 (by omega)).trans (le_self_pow₀ analytic_approx (by norm_num)))
    · rw [← h_degree_bound_35]; exact hDz.trans (h_sixteen_le_t.trans ht_pow_bound)
  have h_nat_cast_mem : (base_height_threshold h : ℝ) * Θ ^ (⌈galois_orbit_finiteness_2⌉₊ + 18 * ⌈orbit_closure_and_subspace_codimension⌉₊ + algebraic_height_bounds_3 + 20) ≤ R := hS.h_five_n_le_r
  have h_pow_le_pow_62 : Θ ^ 8 ≤ Θ ^ (⌈galois_orbit_finiteness_2⌉₊ + 18 * ⌈orbit_closure_and_subspace_codimension⌉₊ + algebraic_height_bounds_3 + 20) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have h_theta_ge_eight : Θ ^ 8 ≤ sc.T := theta_pow_le_u 8 (by omega)
  have hR1 : (1 : ℝ) ≤ R := by
    have a : (1 : ℝ) ≤ Θ ^ (⌈galois_orbit_finiteness_2⌉₊ + 18 * ⌈orbit_closure_and_subspace_codimension⌉₊ + algebraic_height_bounds_3 + 20) := one_le_pow₀ h_defect_lower_bound
    exact (one_le_mul_of_one_le_of_one_le h_base_height_ge_one a).trans h_nat_cast_mem
  have h_theta_le_sc_t : Θ ^ consistency_on_inl ≤ sc.T := theta_pow_le_u consistency_on_inl (by omega)
  have theta_pow_bound : (R : ℝ) / base_height_threshold h ≤ Θ ^ consistency_on_inl := by
    rw [div_le_iff₀ h_varpi_ne_zero]; linarith
  have radius_le_scale : (R : ℝ) ≤ h * sc.T :=
    hR.trans (mul_le_mul varpi_le_h h_theta_le_sc_t (by positivity) (by linarith))
  have log_nonneg_5 : 0 ≤ Real.log (6 * R) := Real.log_nonneg (by linarith)
  have log_bound_24 : Real.log (6 * R) ≤ 5 + Θ := by
    have h1 : Real.log (6 * R) ≤ Real.log (6 * (h * sc.T)) := Real.log_le_log (by linarith) (by linarith)
    have e : Real.log (6 * (h * sc.T)) = Real.log 6 + Real.log (h * sc.T) :=
      Real.log_mul (by norm_num) (mul_pos height_bound_with_discriminant_height_and_lattice_definitions valuation_subring_integral).ne'
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have second_component_4 : (R : ℝ) * Real.log (6 * R) / base_height_threshold h ≤ sc.T ^ 2 := by
    have e : (R : ℝ) * Real.log (6 * R) / base_height_threshold h = (R / base_height_threshold h) * Real.log (6 * R) := by ring
    rw [e, sq]
    exact mul_le_mul (theta_pow_bound.trans h_theta_le_sc_t) (by linarith) log_nonneg_5 (by linarith)
  have h_nonneg_12 : (0 : ℝ) ≤ m * σ := by positivity
  have h_one_le_nu : (1 : ℝ) ≤ m * σ := one_le_mul_of_one_le_of_one_le hm1 hσ1
  have h_sq_bound_3 : ((m : ℝ) * σ + label_set + 1) ^ 2 ≤ 9 * ((m : ℝ) * σ) ^ 2 := polynomial_power_bounds.sum_square_bound_polynomial_power_bounds h_one_le_nu h_o_nonneg_2 h_label_bound
  have h_m_sigma_sq_le : ((m : ℝ) * σ) ^ 2 ≤ sc.T ^ 14 := by
    have a : (m : ℝ) * σ ≤ Θ * Θ ^ 3 := mul_le_mul h_m_le_theta h_sigma_theta_unit (by linarith) (by linarith)
    have b : ((m : ℝ) * σ) ^ 2 ≤ (Θ * Θ ^ 3) ^ 2 := pow_le_pow_left₀ h_nonneg_12 a 2
    have e : (Θ * Θ ^ 3) ^ 2 = Θ ^ 8 := by ring
    have c : sc.T ≤ sc.T ^ 14 := le_self_pow₀ analytic_approx (by norm_num)
    linarith
  have hsum : ∑ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) * (fun _ : cone_evaluation_bounds.option_int_type => h_structure) (example_values i) = 10 * h_structure := by
    simp [Fin.sum_univ_three, example_values, mk_renaming_perm]; ring
  have h_aux_le_sc : orbit_closure_and_subspace_codimension ≤ sc.T := by linarith
  have hc1 : (base_height_threshold h : ℝ) * (4 * monic_poly_invertibility_envelope + 4 * label_set + 2) + 4 ≤ R :=
    polynomial_power_bounds.linear_combination_bound_R h_base_height_ge_one h_nonneg_ratio_3 h_witness_12 h_o_nonneg_2 h_label_bound hΘ h_pow_le_pow_62 h_nat_cast_mem
  have norm_inv_two_complex_le_one : (R : ℝ) / base_height_threshold h + 4 * monic_poly_invertibility_envelope + 4 * label_set + 10 ≤ sc.T ^ 2 :=
    polynomial_power_bounds.quadratic_bound_T hT (theta_pow_bound.trans h_theta_le_sc_t) h_witness_12 h_label_bound h_theta_ge_eight hΘ
  have hV : (base_height_threshold h : ℝ) * ((m : ℝ) * σ + label_set + 1) ^ 2 ≤ 9 * (h * sc.T ^ 14) := by
    have a : ((m : ℝ) * σ + label_set + 1) ^ 2 ≤ 9 * sc.T ^ 14 := by linarith
    have b := mul_le_mul varpi_le_h a (by positivity) height_bound_with_discriminant_height_and_lattice_definitions.le
    linarith [show h * (9 * sc.T ^ 14) = 9 * (h * sc.T ^ 14) by ring]
  have hc3 : orbit_closure_and_subspace_codimension * (∑ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) * (fun _ : cone_evaluation_bounds.option_int_type => h_structure) (example_values i) +
      base_height_threshold h * ((m : ℝ) * σ + label_set + 1) ^ 2 + R * Real.log (6 * R) / base_height_threshold h +
      (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    rw [hsum]
    refine polynomial_power_bounds.weighted_sum_bound_S (by linarith) h_aux_le_sc hDz hV second_component_4 c6_norm_bound hT norm_le_one_2 ?_ ht_pow_bound
    have a : 0 ≤ (base_height_threshold h : ℝ) * ((m : ℝ) * σ + label_set + 1) ^ 2 := by positivity
    have b : 0 ≤ (R : ℝ) * Real.log (6 * R) / base_height_threshold h :=
      div_nonneg (mul_nonneg (by positivity) log_nonneg_5) h_varpi_ne_zero.le
    linarith
  have h_hom_bound := (hu w sieve_card_bound (base_height_threshold h) deficiency_eq_one R (fun v => make_filter_object (w := w) m v (lifted_eval 𝓔 N)) (fun _ => h_structure)
    h_nonneg_ratio_3 h_o_nonneg_2 h_nonneg_12 (fun _ => h_frame_derivative) (fun i => (hfl _).1) (fun i => (hfl _).2) hc1 norm_inv_two_complex_le_one hc3).1
  have coeff_map_2 : label_set + sc.T⁻¹ + 1 / (base_height_threshold h : ℝ) ≤ 3 := by linarith
  have h_poly_coeff_nonneg : 0 ≤ label_set + sc.T⁻¹ + 1 / (base_height_threshold h : ℝ) := by
    have : 0 ≤ 1 / (base_height_threshold h : ℝ) := by positivity
    linarith
  have h_continuous_theta : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) = 5 * m := by push_cast; ring
  have h_sigma_bound : 20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 7 := by
    rw [h_continuous_theta]
    have a : 20 * (5 * (m : ℝ)) ≤ 2 * Θ ^ 2 := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
      nlinarith only [b, h_m_le_theta, show Θ ^ 2 = Θ * Θ from sq Θ, hΘ]
    exact polynomial_power_bounds.product_bound_theta_seventh hΘ (by positivity) a (by linarith) h_sigma_theta_unit log_ratio_nonneg_3 log_ratio_bound_4
  have h_bound_112 : orbit_closure_and_subspace_codimension * (label_set + sc.T⁻¹ + 1 / (base_height_threshold h : ℝ)) ≤ 3 * Θ := by
    have a := mul_le_mul_of_nonneg_left coeff_map_2 (by linarith : (0 : ℝ) ≤ orbit_closure_and_subspace_codimension)
    linarith
  have h_theta_maps_to_s : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ sc.T ^ 2 := by
    rw [h_continuous_theta]
    have a : (5 : ℝ) * m ≤ sc.T := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_cast_nonneg_4.le
      linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
    exact a.trans (le_self_pow₀ analytic_approx (by norm_num))
  have iterated_tower_bounds_2 : 10 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral.le
  have h_remaining_23 : 3 * ((R : ℝ) / base_height_threshold h) + orbit_closure_and_subspace_codimension * (label_set + sc.T⁻¹ + 1 / (base_height_threshold h : ℝ)) ≤ sc.T ^ 2 := by
    linarith
  have h_extra_15 : 3 * ((R : ℝ) / base_height_threshold h) + orbit_closure_and_subspace_codimension * (label_set + sc.T⁻¹ + 1 / (base_height_threshold h : ℝ)) +
      20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 1 ≤ sc.T ^ 2 := by
    have a : Θ ^ 7 ≤ sc.T := theta_pow_le_u 7 (by omega)
    linarith
  have sum_abs_nonneg : 0 ≤ ∑ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) * (fun _ : cone_evaluation_bounds.option_int_type => h_structure) (example_values i) := by
    rw [hsum]; linarith
  have hdc_2 : ∑ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) * (fun _ : cone_evaluation_bounds.option_int_type => h_structure) (example_values i) +
      orbit_closure_and_subspace_codimension * (base_height_threshold h * ((m : ℝ) * σ + label_set + 1) ^ 2 + R * Real.log (6 * R) / base_height_threshold h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    have a : ∑ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) * (fun _ : cone_evaluation_bounds.option_int_type => h_structure) (example_values i) ≤
        orbit_closure_and_subspace_codimension * ∑ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) * (fun _ : cone_evaluation_bounds.option_int_type => h_structure) (example_values i) :=
      le_mul_of_one_le_left sum_abs_nonneg height_scaling
    have e : orbit_closure_and_subspace_codimension * (∑ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) * (fun _ : cone_evaluation_bounds.option_int_type => h_structure) (example_values i) +
        base_height_threshold h * ((m : ℝ) * σ + label_set + 1) ^ 2 + R * Real.log (6 * R) / base_height_threshold h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) =
        orbit_closure_and_subspace_codimension * ∑ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) * (fun _ : cone_evaluation_bounds.option_int_type => h_structure) (example_values i) +
        orbit_closure_and_subspace_codimension * (base_height_threshold h * ((m : ℝ) * σ + label_set + 1) ^ 2 + R * Real.log (6 * R) / base_height_threshold h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
    linarith
  have h_k_g_snd := matrix_word_data.predicate_theta_transform_bound sieve_card_bound ((5 : ℝ≥0) * (m : ℝ≥0)) h_theta_maps_to_s hσ1 h_linarith_bound hcard h_remaining_23 h_extra_15 hdc_2 h_hom_bound
  unfold filter_refinement filter_construction_sieve_constructions_2
  refine matrix_word_data.predicate_monotone_upper_predicate_height_bounds h_k_g_snd ?_ ?_ ?_
  ·
    have house_pow_le_pow_house : Θ ^ consistency_on_inl * Θ ^ 8 ≤ Θ ^ (consistency_on_inl + (⌈galois_orbit_finiteness_2⌉₊ + 18 * ⌈orbit_closure_and_subspace_codimension⌉₊ + algebraic_height_bounds_3 + 20)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_defect_lower_bound (by omega)
    exact (polynomial_power_bounds.log_sqrt_upper_bound hΘ (one_le_pow₀ h_defect_lower_bound) theta_pow_bound h_bound_112 h_sigma_bound).trans house_pow_le_pow_house
  ·
    obtain ⟨K, h_compact_covering⟩ : ∃ K : ℝ, K = (⌈galois_orbit_finiteness_2⌉₊ : ℝ) + 18 * (⌈orbit_closure_and_subspace_codimension⌉₊ : ℝ) + algebraic_height_bounds_3 + 20 := ⟨_, rfl⟩
    rw [cone_element_from_finset, ← h_compact_covering]
    have h_18_le_k : 18 * orbit_closure_and_subspace_codimension ≤ K := by rw [h_compact_covering]; linarith only [le_ceil_bound, hn1, hn3]
    have elem_plus_two_le_k : (algebraic_height_bounds_3 : ℝ) + 2 ≤ K := by rw [h_compact_covering]; linarith only [hn1, hn2]
    have k_u_pow_eq : (20 : ℝ) ≤ K := by rw [h_compact_covering]; linarith only [hn1, hn2, hn3]
    have log_bound_10 : Real.log N + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m) ≤
        Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : ((algebraic_height_bounds_3 : ℝ) + 2) * m ≤ K * m := mul_le_mul_of_nonneg_right elem_plus_two_le_k (by positivity)
      have h2 : ((algebraic_height_bounds_3 : ℝ) + 2) * Real.log (κ * m) ≤ K * Real.log (κ * m) :=
        mul_le_mul_of_nonneg_right elem_plus_two_le_k h_log_nonneg_33
      linarith
    have h_alg_indep_apply : (1 : ℝ) ≤ Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : (20 : ℝ) * 1 ≤ K * m := mul_le_mul k_u_pow_eq hm1 (by norm_num) (by linarith)
      have h2 : 0 ≤ K * Real.log (κ * m) := mul_nonneg (by linarith) h_log_nonneg_33
      linarith
    have one_le_h : (1 : ℝ) ≤ κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_kappa_ge_one (by linarith)) h_alg_indep_apply
    have l_le_l_plus_kq : (κ : ℝ) * (m + 1) * (Real.log N + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) + 1 ≤
        2 * (κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m))) := by
      have := mul_le_mul_of_nonneg_left log_bound_10 (by positivity : (0 : ℝ) ≤ κ * (m + 1))
      linarith
    obtain ⟨gauge_maps_and_lattice_decompositions, h_diff_on_ball_2⟩ : ∃ gauge_maps_and_lattice_decompositions : ℝ, gauge_maps_and_lattice_decompositions = κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) := ⟨_, rfl⟩
    rw [← h_diff_on_ball_2] at l_le_l_plus_kq one_le_h ⊢
    have h_gauge_pos : 0 ≤ gauge_maps_and_lattice_decompositions := by linarith
    have hsq : ((m : ℝ) * σ + label_set + 1) ^ 2 ≤ 18 * ((m : ℝ) ^ 2 * gauge_maps_and_lattice_decompositions) := by
      have a : ((m : ℝ) * σ) ^ 2 = (m : ℝ) ^ 2 * σ ^ 2 := by ring
      have b := mul_le_mul_of_nonneg_left l_le_l_plus_kq (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      rw [← h_sigma_sq_eq] at b
      linarith
    have hP : orbit_closure_and_subspace_codimension * ((base_height_threshold h : ℝ) * ((m : ℝ) * σ + label_set + 1) ^ 2) ≤ K * base_height_threshold h * m ^ 2 * gauge_maps_and_lattice_decompositions := by
      have h0 : (0 : ℝ) ≤ base_height_threshold h * ((m : ℝ) ^ 2 * gauge_maps_and_lattice_decompositions) := by positivity
      have h1 : orbit_closure_and_subspace_codimension * ((base_height_threshold h : ℝ) * ((m : ℝ) * σ + label_set + 1) ^ 2) ≤
          orbit_closure_and_subspace_codimension * ((base_height_threshold h : ℝ) * (18 * ((m : ℝ) ^ 2 * gauge_maps_and_lattice_decompositions))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq h_varpi_ne_zero.le) (by linarith)
      have h2 : 18 * orbit_closure_and_subspace_codimension * ((base_height_threshold h : ℝ) * ((m : ℝ) ^ 2 * gauge_maps_and_lattice_decompositions)) ≤ K * ((base_height_threshold h : ℝ) * ((m : ℝ) ^ 2 * gauge_maps_and_lattice_decompositions)) :=
        mul_le_mul_of_nonneg_right h_18_le_k h0
      have e1 : orbit_closure_and_subspace_codimension * ((base_height_threshold h : ℝ) * (18 * ((m : ℝ) ^ 2 * gauge_maps_and_lattice_decompositions))) = 18 * orbit_closure_and_subspace_codimension * ((base_height_threshold h : ℝ) * ((m : ℝ) ^ 2 * gauge_maps_and_lattice_decompositions)) := by
        ring
      have e2 : K * ((base_height_threshold h : ℝ) * ((m : ℝ) ^ 2 * gauge_maps_and_lattice_decompositions)) = K * base_height_threshold h * m ^ 2 * gauge_maps_and_lattice_decompositions := by ring
      linarith
    have param_le_theta : orbit_closure_and_subspace_codimension ≤ Θ := by linarith
    have hX1 : orbit_closure_and_subspace_codimension * ((R : ℝ) * Real.log (6 * R) / base_height_threshold h) ≤ Θ * sc.T ^ 2 :=
      mul_le_mul param_le_theta second_component_4 (div_nonneg (mul_nonneg (by positivity) log_nonneg_5) h_varpi_ne_zero.le) (by linarith)
    have hX2 : orbit_closure_and_subspace_codimension * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ Θ * sc.T ^ 13 :=
      mul_le_mul param_le_theta c6_norm_bound s_pow_le_l (by linarith)
    rw [hsum]
    exact polynomial_power_bounds.mixed_bound_B_plus hDz hP hX1 hX2 c6_norm_bound h_scaled_bound_le_threshold hT (factorial_degree_bound 15 (by omega))
  ·
    rw [h_label_set, h_continuous_theta]
    exact polynomial_power_bounds.sum_integral_inequality hΘ valuation_subring_integral (by rw [← pow_mul]; exact theta_pow_le_u 200 (by omega)) (by linarith)
      (by linarith) h_m_le_theta h_c_nonneg index_membership h_varpi_ne_zero h_sc_bound_2

end spectral_character_approximation.Base
