module

public import Proofs.lattice_encoding_bounds
public import Proofs.large_x_inequality
public import Proofs.log_power_inequalities_2
public import Proofs.sieve_construction_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

set_option maxHeartbeats 800000 in
theorem choice : ∀ x_threshold : ℝ, 0 < x_threshold → ∀ carlson_lucks_ideal : ℝ, ∃ C residue_norm_map : ℝ, carlson_lucks_ideal ≤ C ∧
    ∀ ϑ h₀ a : ℝ, 0 < ϑ → 0 < h₀ → ∀ C₁ K c₀ : ℕ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧
    ∀ ce : ℕ, 20 ≤ ce → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (carlson_lucks_ideal + 2 * x_threshold) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (sc : sieve_parameter_context) (h : ℝ), sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
    ∃ (Θ : ℝ) (kl uniform_zero_bound triangular_number_shifted R W : ℕ),
      lattice_parameter_constraints ce C₁ c₀ B x sc h η ((n : ℝ) ^ (-x_threshold)) Θ n ⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ kl uniform_zero_bound triangular_number_shifted R ∧
      x ≤ Θ ∧ (R : ℝ) ≤ base_height_threshold h * Θ ^ (C₁ + 1) ∧ Real.log triangular_number_shifted ≤ residue_norm_map * n * Real.log n ∧
      ((C₁ : ℝ) / (n : ℝ) ^ (-x_threshold)) ^ n * sc.T ^ c₀ ≤ ((2 ^ eq₁ : ℕ) : ℝ) ∧
      ((2 ^ eq₁ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq : ℕ) : ℝ) ∧
      ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ W ∧
      (W : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * sc.T ^ c₀ ≤ triangular_number_shifted ∧
      (triangular_number_shifted : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
        Real.exp (3 * sc.n * Real.log sc.Y) ∧
      Θ ^ (2 * K) ≤ N ∧ (N : ℝ) ≤ Θ ^ (2 * K + 1) := by
  intro x_threshold c_plus_eps_pos carlson_lucks_ideal
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |carlson_lucks_ideal| + 2 * x_threshold + 4 := ⟨_, rfl⟩
  have h_poly_coeff_nonneg : 0 ≤ A := by rw [hA]; linarith [abs_nonneg carlson_lucks_ideal]
  refine ⟨A + 3, A + 7, by rw [hA]; linarith [le_abs_self carlson_lucks_ideal], ?_⟩
  intro ϑ h₀ a h_threshold_pos hh₀ C₁ K c₀
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = |a| + 2 * x_threshold + 3 := ⟨_, rfl⟩
  have a_one_ge_three : 3 ≤ a₁ := by rw [ha₁]; linarith [abs_nonneg a]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈x_threshold⌉₊ + 2000 :=
    ⟨_, rfl⟩
  obtain ⟨hc1, hca, h_coeff_eq_4, hermitian_matrix_eq, h_val_bound_2, homog_submodule_span⟩ := log_exponential_growth_bounds.ceiling_lower_bounds c_plus_eps_pos h_poly_coeff_nonneg a_one_ge_three hc
  refine ⟨a₁ * (2 * K + 1), c, homog_submodule_span, ?_⟩
  intro ce hce B
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have field_descent_valuation_2 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have q_bracket_bound : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  have pm_identity : 0 ≤ 8 * (C₁ : ℝ) * (2 * x_threshold + 2) := by positivity
  have ev_negation_identity : 0 ≤ 8 * ((c₀ : ℝ) + 10) * |B| / ϑ := by positivity
  have four_arg_typed_product : 0 ≤ 8 * |Real.log C₁| := by positivity
  have field_extension_rational_function_closure : 0 ≤ Real.log 10 / x_threshold := div_nonneg field_descent_valuation_2.le c_plus_eps_pos.le
  have pointwise_has_witness : 0 ≤ (A + 5) * Real.log 2 := mul_nonneg (by linarith) hL2.le
  have h_mono_bound_6 : 0 ≤ |B| := abs_nonneg B
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |B| + x_threshold + C₁ + (A + 7) + 8 * (C₁ : ℝ) * (2 * x_threshold + 2) +
      8 * ((c₀ : ℝ) + 10) * |B| / ϑ + 8 * |Real.log C₁| + Real.log 10 / x_threshold + (A + 5) * Real.log 2 + 10 :=
    ⟨_, rfl⟩
  have ps_val_galois : |B| ≤ M := by rw [hM]; linarith
  have h_le_m_2 : x_threshold ≤ M := by rw [hM]; linarith
  have h_c1_le_m : (C₁ : ℝ) ≤ M := by rw [hM]; linarith
  have h_in_z_a : A + 7 ≤ M := by rw [hM]; linarith
  have eight_c_one_bound : 8 * (C₁ : ℝ) * (2 * x_threshold + 2) ≤ M := by rw [hM]; linarith
  have bound_m : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ M := by rw [hM]; linarith
  have h_log_bound_140 : 8 * |Real.log C₁| ≤ M := by rw [hM]; linarith
  have h_log_bound_125 : Real.log 10 / x_threshold ≤ M := by rw [hM]; linarith
  have h_log_upper_bound_7 : (A + 5) * Real.log 2 ≤ M := by rw [hM]; linarith
  have m_ge_ten : 10 ≤ M := by rw [hM]; linarith
  clear pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure pointwise_has_witness hM
  obtain ⟨x₀, hx₀⟩ := large_x_simultaneous_inequalities.large_x_inequalities h₀ ϑ M hh₀ h_threshold_pos
  refine ⟨x₀, fun x hx η eta_le_one h_lift_solution n hn1 hn2 => ?_⟩
  obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := hx₀ x hx
  have beta_t_bound : (100 : ℝ) ≤ x :=
    ((by norm_num : (100 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans e1
  have h_det_norm_lower_bound : (10 : ℝ) ^ 5000 ≤ x ∨ False := Or.inl e1
  clear e1 hx₀
  obtain ⟨l_x_prime_eq, h_eval_eq_zero⟩ := log_exponential_growth_bounds.log_growth_bounds beta_t_bound m_ge_ten bounded_height_and_index_main_implication
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_lower_bound_43 : (16 : ℝ) ≤ x := by linarith
  have log_nonneg_22 : 0 ≤ Real.log x := by linarith
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  obtain ⟨quadratic_form_real_part_nonnegativity, hm_root, hnx, struct_factor_bound_def, h_log_interval_bound, h_growth_bound_10⟩ := log_exponential_growth_bounds.log_interval_chain h_threshold_pos hx1 hn1 hn2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
  obtain ⟨h_eps_inv_mul, hε0, h_nonneg_product_6, eps_le_tenth, h_epsilon_bound_3⟩ := log_exponential_growth_bounds.negative_power_identities c_plus_eps_pos quadratic_form_real_part_nonnegativity (h_log_bound_125.trans h_log_interval_bound)
  set ε : ℝ := (n : ℝ) ^ (-x_threshold) with hε
  have h_log_ge_one : 1 ≤ Real.log n := by linarith
  have eps_bound_sum : ε⁻¹ ≤ x ^ x_threshold := by rw [h_eps_inv_mul]; exact Real.rpow_le_rpow quadratic_form_real_part_nonnegativity.le hnx c_plus_eps_pos.le
  obtain ⟨h_kappa_ge_one, ceiling_log_bound_2, h_kappa_x_eq⟩ := log_exponential_growth_bounds.ceiling_log_bound quadratic_form_real_part_nonnegativity hε0 eps_le_tenth h_nonneg_product_6 h_log_ge_one h_lower_bound_43 eps_bound_sum
  set κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊ with hκ
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = x ^ a₁ := ⟨_, rfl⟩
  have h_x_le_theta : x ≤ Θ := by rw [hΘ]; simpa using hrp (show (1 : ℝ) ≤ a₁ by linarith)
  have x_sq_le_theta : x ^ 2 ≤ Θ := by rw [hΘ, ← Real.rpow_two]; exact hrp (by linarith)
  have kappa_le_theta : (κ : ℝ) ≤ Θ := h_kappa_x_eq.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have h_param_16 : ε⁻¹ ≤ Θ := eps_bound_sum.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have n_le_theta : (n : ℝ) ≤ Θ := hnx.trans h_x_le_theta
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (n : ℝ) * Real.log n := ⟨_, rfl⟩
  have nonneg_l : 0 ≤ ℓ := by rw [hℓ]; exact mul_nonneg quadratic_form_real_part_nonnegativity.le (by linarith)
  have log_le_l : Real.log n ≤ ℓ := by rw [hℓ]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_log_lower_bound_7 : (A + 5) * Real.log 2 ≤ ℓ := by linarith
  have h_linear_expansion : ℓ ≤ n * Real.log x := by rw [hℓ]; exact mul_le_mul_of_nonneg_left h_growth_bound_10 quadratic_form_real_part_nonnegativity.le
  have h_log_le_l : n * (ϑ * Real.log x) ≤ ℓ := by rw [hℓ]; exact mul_le_mul_of_nonneg_left struct_factor_bound_def quadratic_form_real_part_nonnegativity.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌈ℓ / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨hu1, hu2⟩ := log_exponential_growth_bounds.ceil_log2_mul_log2_bounds nonneg_l
  rw [← hu] at hu1 hu2
  obtain ⟨k₁, hk⟩ : ∃ k₁ : ℕ, k₁ = ⌈A⌉₊ := ⟨_, rfl⟩
  have from_membership : A ≤ k₁ := by rw [hk]; exact Nat.le_ceil A
  have transfer_prop_a : (k₁ : ℝ) ≤ A + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one h_poly_coeff_nonneg).le
  have h_nonneg_prod_8 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have matroid_iso : 1 ≤ Θ ^ (2 * K) := one_le_pow₀ (by linarith)
  have h_factorial_bound : (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Θ ^ (2 * K))).le
    have h2 : Θ ^ (2 * K) * 2 ≤ Θ ^ (2 * K) * Θ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ]
    linarith
  refine ⟨⌈Θ ^ (2 * K)⌉₊, k₁ * u + u, k₁ * u, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ⌈Θ ^ (2 * K)⌉₊ := matroid_iso.trans (Nat.le_ceil _)
    exact_mod_cast this
  · calc (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := h_factorial_bound
      _ = x ^ (a₁ * (2 * K + 1)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        push_cast
        ring_nf
  · have e : (carlson_lucks_ideal + 2 * x_threshold) * n * Real.log n = (carlson_lucks_ideal + 2 * x_threshold) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul from_membership hu1 nonneg_l (Nat.cast_nonneg _)
    have h2 : (carlson_lucks_ideal + 2 * x_threshold) * ℓ ≤ A * ℓ :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith [le_abs_self carlson_lucks_ideal])              nonneg_l
    push_cast
    linarith
  · have e : (A + 3) * n * Real.log n = (A + 3) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : ((k₁ : ℝ) + 1) * (u * Real.log 2) ≤ (A + 2) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 h_nonneg_prod_8 (by linarith)
    push_cast
    linarith
  intro sc h hS hs1 pfaffian_as_determinant_of_submatrix
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
  obtain ⟨analytic_approx, h_prod_ne_zero, height_product_bound, one_le_ht, h_bound_62, sieve_component_bound, h_le_smul_symm, h_sc_component, component_bounds⟩ := sieve_construction_bounds.sc_component_bounds hx1 hc0 hS
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_nonneg_12 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg one_le_ht
  have log_nonneg_14 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) eta_le_one
  have h_eta_le : η ≤ 1 / 50 := h_lift_solution.trans e2
  have h_eta : η⁻¹ ≤ x ^ |a| := by
    have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) eta_le_one
    rw [Real.rpow_neg hx0.le, inv_inv] at h1
    exact h1.trans (hrp (le_abs_self a))
  have h_log_inv_nonneg : 0 ≤ Real.log ε⁻¹ := by rw [h_nonneg_product_6]; exact mul_nonneg c_plus_eps_pos.le (by linarith)
  have log_inv_le : Real.log ε⁻¹ ≤ x_threshold * Real.log x := by rw [h_nonneg_product_6]; exact mul_le_mul_of_nonneg_left h_growth_bound_10 c_plus_eps_pos.le
  obtain ⟨snd_2, term_dkpmwk, deriv_adjoin⟩ := sieve_construction_bounds.sieve_construction_bound hS height_bound_with_discriminant_height_and_lattice_definitions h_cc_nonzero h_eta_le h_lower_bound_43 l_x_prime_eq c_plus_eps_pos h_le_m_2 bounded_height_and_index_main_implication h_eta h_log_inv_nonneg log_inv_le
    homog_submodule_span h_coeff_eq_4 (by rw [ha₁] at h_val_bound_2; linarith)
  have hb_ne_zero : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) log_nonneg_22
  have b_mul_m_eq_one : |B| * Real.log x ≤ M * Real.log x := mul_le_mul_of_nonneg_right ps_val_galois log_nonneg_22
  have h_log_sc_y_bound : Real.log sc.Y ≤ M * Real.log x := by linarith [hS.log_y_bound_4]
  have h_pow_le_pow_33 : Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) := le_mul_of_one_le_left h_log_nonneg_12 (by linarith)
  have h_log_bound_31 : Real.log (h * sc.T) ≤ |B| * Real.log x := by linarith [hS.log_y_bound_4]
  have h_log_bound_49 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ℓ / 8 := by
    have h1 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ n := bound_m.trans hm_root
    rw [div_le_iff₀ h_threshold_pos] at h1
    have h2 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ((c₀ : ℝ) + 10) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left (h_le_smul_symm.trans h_log_bound_31) (by positivity)
    have h3 : 8 * ((c₀ : ℝ) + 10) * |B| * Real.log x ≤ n * ϑ * Real.log x := mul_le_mul_of_nonneg_right h1 log_nonneg_22
    linarith
  have c1_le_n : (C₁ : ℝ) ≤ n := h_c1_le_m.trans hm_root
  have h_log_bound_5 : (C₁ : ℝ) * Real.log (κ * n) ≤ ℓ / 8 := by
    have h1 : 8 * (C₁ : ℝ) * (2 * x_threshold + 2) ≤ n := eight_c_one_bound.trans hm_root
    have h2 : (C₁ : ℝ) * Real.log (κ * n) ≤ C₁ * ((2 * x_threshold + 2) * Real.log n) := mul_le_mul_of_nonneg_left ceiling_log_bound_2 q_bracket_bound
    have h3 : 8 * (C₁ : ℝ) * (2 * x_threshold + 2) * Real.log n ≤ n * Real.log n :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [hℓ]
    linarith
  have h_c1_exp_bound : (C₁ : ℝ) ≤ Real.exp (Real.log n / 8) := by
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have valuation_compat_3 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      refine log_exponential_growth_bounds.log_bound_exp             valuation_compat_3 ?_
      have := le_abs_self (Real.log C₁)
      linarith
  have fourier_parity : (C₁ : ℝ) ^ n ≤ Real.exp (ℓ / 8) := by
    calc (C₁ : ℝ) ^ n ≤ Real.exp (Real.log n / 8) ^ n := pow_le_pow_left₀ q_bracket_bound h_c1_exp_bound n
      _ = Real.exp (ℓ / 8) := by rw [← Real.exp_nat_mul, hℓ]; congr 1; ring
  have implies_euclidean_plane : ((κ : ℝ) * n) ^ C₁ ≤ Real.exp (ℓ / 8) :=
    log_exponential_growth_bounds.pow_bound_exp (by positivity) (by linarith) h_log_bound_5
  have lie_adj_intertwining : sc.T ^ c₀ ≤ Real.exp (ℓ / 8) := log_exponential_growth_bounds.pow_bound_exp valuation_subring_integral.le (by linarith) (by linarith)
  have weight_decomp_proximity : sc.T ^ 10 ≤ Real.exp (ℓ / 8) :=
    log_exponential_growth_bounds.pow_bound_exp valuation_subring_integral.le (by linarith)
      (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c₀) log_nonneg_14])
  have valuation_integrality_spectral_2 : ∀ k : ℕ, ((C₁ : ℝ) / ε) ^ k ≤ Real.exp (k * ((1 + x_threshold) * Real.log n)) := by
    intro k
    refine log_exponential_growth_bounds.pow_bound_exp (div_nonneg q_bracket_bound hε0.le)
      (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by linarith) (by linarith))) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, Real.log_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · have valuation_compat_3 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      rw [div_eq_mul_inv, Real.log_mul   valuation_compat_3.ne' (inv_pos.2 hε0).ne', h_nonneg_product_6]
      have := Real.log_le_log valuation_compat_3 c1_le_n
      linarith
  have exp_bound_3 : ((C₁ : ℝ) / ε) ^ n ≤ Real.exp ((1 + x_threshold) * ℓ) := (valuation_integrality_spectral_2 n).trans_eq (by rw [hℓ]; ring_nf)
  have h_exp_bound_25 : ((C₁ : ℝ) / ε) ^ (2 * n) ≤ Real.exp ((2 + 2 * x_threshold) * ℓ) :=
    (valuation_integrality_spectral_2 (2 * n)).trans_eq (by rw [hℓ]; push_cast; ring_nf)
  obtain ⟨log_ineq_2, term_cyqaoq, h_exp_le_ceil, h_c_sq_bound, h_applied_6, h_c6_eq, h_cost_monotone⟩ := sieve_construction_bounds.exponential_product_inequalities hA c_plus_eps_pos nonneg_l h_log_lower_bound_7 from_membership transfer_prop_a hu1 hu2 exp_bound_3 h_exp_bound_25
    fourier_parity implies_euclidean_plane lie_adj_intertwining weight_decomp_proximity (pow_nonneg (div_nonneg q_bracket_bound hε0.le) _) (by positivity) (by positivity) (pow_nonneg valuation_subring_integral.le _)
  have h_log_bound_131 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ (A + 7) * n * Real.log n := by
    rw [term_cyqaoq, Real.log_exp, show (A + 7) * n * Real.log n = (A + 7) * ℓ by rw [hℓ]; ring]
    exact log_ineq_2
  have h_log_pow_bound_2 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ Θ := by
    rw [term_cyqaoq, Real.log_exp]
    have h1 : (A + 7) * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right h_in_z_a nonneg_l
    have h2 : ℓ ≤ x * Real.log x := h_linear_expansion.trans (mul_le_mul_of_nonneg_right hnx log_nonneg_22)
    have h3 : M * ℓ ≤ M * (x * Real.log x) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : 0 ≤ M * Real.log x := mul_nonneg (by linarith) log_nonneg_22
    linarith
  have h_sep : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ 2 :=
    (mul_le_mul component_bounds h_log_sc_y_bound h_bound_62 (by linarith)).trans nonzero_weight_existence_main_implication_chains_2
  have root_le_t : x ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_x_pow_c_le_t : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.sc_T_lower_bound
    have h1 : (x ^ (c : ℝ)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le h_x_pow_c_le_t (by norm_num)
    rw [← Real.rpow_mul hx0.le] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_two]
    exact hrp (by linarith)
  have h_one_le_t_pow_2 : sc.e ≤ sc.T ^ (-20 : ℝ) := by
    rw [hS.minimal_poly_degree_equals_height, Real.rpow_neg valuation_subring_integral.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx hce)
  have h_third_3 : Θ ^ c₀ ≤ sc.T := by
    have h_x_pow_c_le_t : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.sc_T_lower_bound
    rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact (hrp hca).trans h_x_pow_c_le_t
  have hϖ : (base_height_threshold h : ℝ) = 2 / 5 * h := by rw [base_height_threshold, Real.coe_toNNReal _ (by linarith)]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(base_height_threshold h : ℝ) * Θ ^ C₁⌉₊ := ⟨_, rfl⟩
  have h_eventually_bound_2 : (R : ℝ) ≤ (base_height_threshold h : ℝ) * Θ ^ (C₁ + 1) := by
    have h_cs_plus_le_theta : 1 ≤ Θ ^ C₁ := one_le_pow₀ (by linarith)
    have hy : 1 ≤ (base_height_threshold h : ℝ) * Θ ^ C₁ := by
      rw [hϖ]
      have : (1 : ℝ) ≤ 2 / 5 * h := by linarith [sc.sc_T_lower_bound]
      exact one_le_mul_of_one_le_of_one_le this h_cs_plus_le_theta
    have h1 : (R : ℝ) ≤ (base_height_threshold h : ℝ) * Θ ^ C₁ + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : (base_height_threshold h : ℝ) * Θ ^ C₁ * 2 ≤ (base_height_threshold h : ℝ) * Θ ^ C₁ * Θ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ, ← mul_assoc]
    linarith
  have h_iterate_ge_two : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) := by
    have h_six_le_e : (h * sc.T) ^ c₀ ≤ Real.exp (Real.log sc.Y) :=
      log_exponential_growth_bounds.pow_bound_exp (by linarith) h_bound_62
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast homog_submodule_span) h_log_nonneg_12).trans sieve_component_bound)
    have h_cone_fibration : (A + 8) * Real.log x ≤ Real.log sc.Y := by
      have h1 := mul_le_mul_of_nonneg_right hermitian_matrix_eq log_nonneg_22
      linarith
    have hsn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
    have ceiling_quotient_formula : (A + 8) * ℓ ≤ (A + 8) * (n * Real.log x) := mul_le_mul_of_nonneg_left h_linear_expansion (by linarith)
    have degree_formula_local_embedding_approximation : n * ((A + 8) * Real.log x) ≤ n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_cone_fibration quadratic_form_real_part_nonnegativity.le
    have unit_shift_lemma : (n : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h_bound_62
    have pow_le_exp_bound : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ≤ Real.exp ((A + 7) * ℓ) := by
      rw [term_cyqaoq]; exact Real.exp_le_exp.2 log_ineq_2
    exact sieve_construction_bounds.exp_product_upper_bound_sieve_construction_bounds h_poly_coeff_nonneg nonneg_l pow_le_exp_bound fourier_parity implies_euclidean_plane h_six_le_e (by positivity) (by positivity)
      (pow_nonneg (by linarith) _) (by linarith) (le_mul_of_one_le_left h_bound_62 hsn)
  have lattice_constraints : lattice_parameter_constraints ce C₁ c₀ B x sc h η ε Θ n κ ⌈Real.log ε⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊
      (2 ^ (k₁ * u + u + 2 * u)) R :=
    { transcendental_adjoin_dedekind_finite := spectral_character_approximation.main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx1 homog_submodule_span hS
      hh := height_bound_with_discriminant_height_and_lattice_definitions
      hη := h_cc_nonzero
      eta_bound := h_eta_le
      wide := snd_2
      h_decay_bound_8 := deriv_adjoin
      main_hypothesis_implies_conclusion_main_hypothesis_bundle := by
        unfold zmod_equidistribution_main.sieve_condition
        exact ⟨h_det_norm_lower_bound.elim (fun h5 => h5.trans h_prod_ne_zero) False.elim, h_sep.trans root_le_t, h_one_le_t_pow_2⟩
      h_decay_bound_5 := term_dkpmwk
      h_dim_ge_two := by
        have : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
        omega
      ε_pos := hε0
      epsilon_upper_bound_one_over_hundred := h_epsilon_bound_3
      kappa_threshold := rfl
      m_pos := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      m_leq_D_n := hs1
      m_le_theta := n_le_theta
      kappa_le_theta_2 := kappa_le_theta
      h_inv_eps_le_theta := h_param_16
      log_y_le_theta := by linarith
      hundred_le_Theta := by linarith
      theta_c_le_t := h_third_3
      c_le_theta := by linarith
      h_log_bound_83 := h_sep.trans x_sq_le_theta
      log_scale_bound := by linarith
      eta_inv_bound := h_eta.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith))
      lattice_param_eq := rfl
      perm_commutes_with_indexing := rfl
      n_at_least_eight := h_exp_le_ceil
      lattice_norm_exp_bound := h_log_pow_bound_2
      h_five_n_le_r := by rw [hR]; exact Nat.le_ceil _ }
  exact ⟨Θ, ⌈Real.log ε⁻¹ / η⌉₊, ⌈Real.log 2 / η⌉₊, 2 ^ (k₁ * u + u + 2 * u), R, 2 ^ (k₁ * u + u + u), lattice_constraints,
    h_x_le_theta, h_eventually_bound_2, h_log_bound_131, h_c_sq_bound, h_applied_6, h_c6_eq, h_cost_monotone, h_iterate_ge_two, Nat.le_ceil _, h_factorial_bound⟩

end spectral_character_approximation.Base
