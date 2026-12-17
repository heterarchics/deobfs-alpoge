module

public import Proofs.diophantine_sieve_data
public import Proofs.root_monotonicity_diophantine
public import Proofs.bounded_approximation_decay
public import Proofs.iterative_decoupling
public import Proofs.admissible_function_sieve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.real_power_log_identities

theorem exists_root_for_large_T {T : ℝ} (hT : 1 ≤ T) :
    (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100000 : ℕ) = T ∧ T ^ (1 / 1000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) ∧
      T ^ (-(9 / 10 : ℝ)) = ((T ^ (1 / 10 ^ 5 : ℝ)) ^ (90000 : ℕ))⁻¹ := by
  have valuation_subring_integral : 0 ≤ T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral, ← Real.rpow_neg valuation_subring_integral]; norm_num

theorem log_times_eta_le_one {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 100) : (subexponential_matrix.log_threshold_exponent η : ℝ) * η ≤ 1 := by
  unfold subexponential_matrix.log_threshold_exponent
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
  have h4 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
  linarith

theorem log_nonneg_for_positive_eta {η : ℝ} (hη : 0 < η) : 0 ≤ subexponential_matrix.log_threshold_exponent η := by
  unfold subexponential_matrix.log_threshold_exponent
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem ceiling_log_bound_for_T_pow_10 {T : ℝ} (hT : 1 ≤ T) :
    T ^ 10 ≤ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ∧ (2 : ℝ) ^ ⌈10 * Real.logb 2 T⌉₊ ≤ 2 * T ^ 10 ∧
      (⌈10 * Real.logb 2 T⌉₊ : ℝ) < 10 * Real.logb 2 T + 1 := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_last_bound_3 : 0 ≤ 10 * Real.logb 2 T := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hT
    linarith
  set j := ⌈10 * Real.logb 2 T⌉₊ with hj
  have hj1 : 10 * Real.logb 2 T ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < 10 * Real.logb 2 T + 1 := Nat.ceil_lt_add_one h_last_bound_3
  have house_pow_le_pow_house : (2 : ℝ) ^ (10 * Real.logb 2 T) = T ^ 10 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) valuation_subring_integral]
    norm_cast
  have iterated_ratio_eq_g : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
  refine ⟨?_, ?_, hj2⟩
  · rw [iterated_ratio_eq_g, ← house_pow_le_pow_house]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj1
  · rw [iterated_ratio_eq_g]
    calc (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (10 * Real.logb 2 T + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj2.le
      _ = 2 * T ^ 10 := by rw [Real.rpow_add (by norm_num), house_pow_le_pow_house, Real.rpow_one]; ring

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.real_power_log_identities

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

set_option maxHeartbeats 800000 in
theorem main_descent_or_decimation_estimate (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ}
    {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m h₀ e : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → grid_function_type} {D R o ε U : ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (2 ^ (h₀ + 1) * Fintype.card σ) →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) → m ≤ sc.n →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (e : ℝ) * Real.log 2 ≤ witt_vector_root_data → 7 * sc.n ≤ e → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ e' : ℕ, e' ≤ e ∧ e ≤ e' + sc.n ∧
        ∃ s' : approximation_data_admissible_function_sieve w sc h η (binary_threshold_indicator h₀ P) (fun _ => 2 ^ e') (2 ^ h₀ * (D + h)) (Θ ^ 4)
            (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)),
          ∀ δ : ℝ, 0 ≤ δ → zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y (3 * sc.n * Real.log sc.Y) U δ →
            zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (binary_threshold_indicator h₀ P)) s'.y (3 * sc.n * Real.log sc.Y) (U - Θ)
              (2 ^ (h₀ + 1) * (δ + η)) := by
  obtain ⟨cS, h_smooth_number_bound⟩ := main_iterative_decoupling_estimate
  obtain ⟨h_composite_bound_3, composite_bound_approximation_framework, hW⟩ := existence_of_bounded_approximation_zero_shift hH
  obtain ⟨h_lower_bound_17, hF⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence (max composite_bound_approximation_framework (max cS 10))
  refine ⟨max h_lower_bound_17 h_composite_bound_3, max composite_bound_approximation_framework (max cS 10), fun ce hce => ?_⟩
  obtain ⟨cF, hF'⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨power_of_two_bound_approximation_framework, hW'⟩ := hW ce (le_trans (le_max_right _ _) hce)
  refine ⟨max cF (max power_of_two_bound_approximation_framework cS), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η m h₀ e σ _ _ _ P D R o ε U hx hst intro_hypothesis hmn extension_defect threshold_bound_indexing_construction r_nonneg h_poly_eval_zero_2 hD0 h_derivative_extension h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem
    hz_mem w_pos_seven aux_result s
  have h_linear_combination := hst.mono hx (le_max_left cF (max power_of_two_bound_approximation_framework cS)) le_rfl le_rfl
  have h_mono_bound_4 := hst.mono hx ((le_max_left power_of_two_bound_approximation_framework cS).trans (le_max_right cF (max power_of_two_bound_approximation_framework cS)))
    (le_max_left composite_bound_approximation_framework (max cS 10)) le_rfl
  obtain ⟨h_omega_tends_zero, heC, height_product_bound, h_proximity, h_lo_bounded, -, h_intro_var_28, h_decomposition_prop_2, h_theta_4, h_last_component_8⟩ := hF' hx h_linear_combination
  clear hF hF'
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := h_omega_tends_zero.1
  have h_t_le_sq : (10 : ℝ) ^ 20 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) field_descent_to_polynomial
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_le_sq
  clear field_descent_to_polynomial
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_main_result_2 : 10 ≤ max composite_bound_approximation_framework (max cS 10) := (le_max_right cS 10).trans (le_max_right _ _)
  have hCS : cS ≤ max composite_bound_approximation_framework (max cS 10) := (le_max_left cS 10).trans (le_max_right _ _)
  have h_pow_le_h : sc.T ^ 10 ≤ h := (pow_le_pow_right₀ analytic_approx h_main_result_2).trans h_last_component_8
  have norm_le_one_2 : 1 ≤ h := (one_le_pow₀ analytic_approx).trans h_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h_cc_nonzero : 0 < η := hst.h_eta_pos_4
  have eta_le_one : η ≤ 1 / 10000 := hst.step.eta_le_s_neg_three
  have hM : (2 : ℝ) ^ (h₀ + 1) * Fintype.card σ ≤ Θ := by exact_mod_cast hst.step.names
  have hK : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have imaginary_part_inequality : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have haK : 2 * ((2 : ℝ) ^ h₀ * Fintype.card σ) ≤ Θ := by rw [pow_succ] at hM; linarith
  have main_implication_one_holds_number_theoretic_transfer : 2 * (2 : ℝ) ^ h₀ ≤ Θ := by
    linarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
  have log_ge_one : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
  have log_mul_split : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' valuation_subring_integral.ne'
  have h_ratio_eq_lam : 0 ≤ Real.log h := Real.log_nonneg norm_le_one_2
  have h_covering : sc.T ≤ sc.Y := height_product_bound.trans (h_proximity.trans h_lo_bounded)
  have h_log_y_eq : 1 ≤ Real.log sc.Y := log_ge_one.trans (Real.log_le_log valuation_subring_integral h_covering)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_sep : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.param_b_n_k_product.trans hst.w_le_theta
  have n_le_theta : (sc.n : ℝ) ≤ Θ := by linarith [mul_le_mul_of_nonneg_left h_log_y_eq quadratic_form_real_part_nonnegativity]
  have h_log_bound_51 : Real.log (h * sc.T) ≤ Θ := hst.hT.trans hst.w_le_theta
  have h_h0_nonneg_2 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have struct_factor_bound_def : 100 * ((h₀ : ℝ) + 1) * Real.log sc.T ≤ sc.n :=
    (mul_le_mul_of_nonneg_left (by rw [log_mul_split]; linarith) (by positivity)).trans aux_result
  have h_log_sc_le_theta : Real.log sc.T ≤ Θ / 100 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ h₀ + 1) (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have h_log_le_7 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have h_log_nonneg_5 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le norm_le_one_2 (one_le_pow₀ analytic_approx))
  have hz : (e : ℝ) * Real.log 2 ≤ Θ := hz_mem.trans hst.w_le_theta
  have hn2 : 2 ≤ sc.n := hst.step.h_threshold_8
  have h_log_two_nonneg := Real.log_two_gt_d9
  have coordinate_satisfies_H : 1 ≤ (e : ℝ) * Real.log 2 := by
    have : (14 : ℝ) ≤ e := by exact_mod_cast (show 14 ≤ e by omega)
    linarith [mul_le_mul this h_log_two_nonneg.le (by norm_num) (by positivity)]
  obtain ⟨h_uniformizer_mem, root_le_t, h_root_exists⟩ := real_power_log_identities.exists_root_for_large_T analytic_approx
  set t := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have h_theta_ge_ten : Θ ^ 10 ≤ t := (pow_le_pow_right₀ (by linarith) h_main_result_2).trans h_theta_4
  have theta_le_t : Θ ≤ t := (le_self_pow₀ (by linarith) (by norm_num)).trans h_theta_ge_ten
  have h_theta_ineq : Θ ^ 6 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h_theta_ge_ten
  have t_lower_bound_6 : (10 : ℝ) ^ 20 ≤ t :=
    le_trans (by norm_num : (10 : ℝ) ^ 20 ≤ 100 ^ 10) ((pow_le_pow_left₀ (by norm_num) hΘ 10).trans h_theta_ge_ten)
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := le_trans (by norm_num) t_lower_bound_6
  have h_t_sq_le : t ^ 2 ≤ sc.T := by rw [← h_uniformizer_mem]; exact pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)
  have t_ge_hundred : (100 : ℝ) ≤ t := le_trans (by norm_num) t_lower_bound_6
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := by linarith
  have htT : 100 * t ≤ sc.T := by linarith [mul_le_mul_of_nonneg_right t_ge_hundred height_of_finite_family_nonneg]
  have height_of_pair_u_one : t ^ 2 ≤ t ^ 100 := pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)
  have h_det_norm_lower_bound : 10 ^ 6 * Θ ≤ t ^ 100 := by
    linarith [mul_le_mul_of_nonneg_right (le_trans (by norm_num) t_lower_bound_6 : (10 : ℝ) ^ 6 ≤ t) height_of_finite_family_nonneg]
  have ht_monotone_in_diameter : t ≤ t ^ 100 := le_self_pow₀ height_eq_one_when_in_ring (by norm_num)
  have h_t_power_bound : 100 * t ^ 100 ≤ sc.T := by
    rw [← h_uniformizer_mem]
    calc 100 * t ^ 100 ≤ t * t ^ 100 := mul_le_mul_of_nonneg_right t_ge_hundred (pow_nonneg height_of_finite_family_nonneg 100)
      _ = t ^ 101 := by ring
      _ ≤ t ^ 100000 := pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)
  rw [root_le_t] at extension_defect threshold_bound_indexing_construction
  obtain ⟨hj1, hj2, h_coe_eq_j⟩ := real_power_log_identities.ceiling_log_bound_for_T_pow_10 analytic_approx
  set j := ⌈10 * Real.logb 2 sc.T⌉₊ with h_j_def_2
  have hjn : 2 * (j : ℝ) * h₀ ≤ sc.n := by
    have hlb : Real.logb 2 sc.T ≤ 1.45 * Real.log sc.T := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h_log_two_nonneg.le (by linarith : (0 : ℝ) ≤ 1.45 * Real.log sc.T)]
    have h_degree_bound_2 : (j : ℝ) ≤ 14.5 * Real.log sc.T + 1 := by linarith
    have h2 : 2 * (j : ℝ) * h₀ ≤ 2 * (14.5 * Real.log sc.T + 1) * h₀ := by gcongr
    linarith [mul_le_mul_of_nonneg_left log_ge_one h_h0_nonneg_2, mul_nonneg h_h0_nonneg_2 (by linarith : (0 : ℝ) ≤ Real.log sc.T)]
  have h_jh0_le_n : 2 * j * h₀ ≤ sc.n := by exact_mod_cast hjn
  have bound_2jk : 2 * j * h₀ ≤ e := by omega
  have coeff_complex_height_bound : 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) := by
    have h5 : 5 * sc.n ≤ e - 2 * j * h₀ := by omega
    have h_five_n_le : 5 * (sc.n : ℝ) ≤ ((e - 2 * j * h₀ : ℕ) : ℝ) := by exact_mod_cast h5
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right h_five_n_le (by linarith : (0 : ℝ) ≤ Real.log 2)]
  have h_tail_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have term_groepa : (5 : ℝ) ≤ Θ ^ (max composite_bound_approximation_framework (max cS 10)) :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have tail_sum_le_eta : 5 * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ η := le_trans (mul_le_mul_of_nonneg_right term_groepa h_tail_sum_bound_3) h_decomposition_prop_2
  have h_fractional_tail : o₁ sc ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hcle : zmod_equidistribution_main.sieve_decay_level3 sc ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_level3 zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have log_bound_hypothesis : 0 ≤ o₁ sc := by unfold o₁ zmod_equidistribution_main.sieve_decay_power; positivity
  have hc0 : 0 ≤ zmod_equidistribution_main.sieve_decay_level3 sc := by unfold zmod_equidistribution_main.sieve_decay_level3 zmod_equidistribution_main.sieve_decay_power; positivity
  have h_log_bound_14 : (2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2) ≤ Θ ^ 2 := by
    linarith [mul_le_mul (by linarith : (2 : ℝ) ^ h₀ * Fintype.card σ ≤ Θ) hz (by linarith) h_cast_nonneg_4.le]
  have hsq : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Θ := by
    calc Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) ≤ Real.sqrt (Θ ^ 2) :=
          Real.sqrt_le_sqrt h_log_bound_14
      _ = Θ := Real.sqrt_sq h_cast_nonneg_4.le
  have h_sqrt_pos := Real.sqrt_nonneg ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2))
  have h_sqrt_log_bound : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T ≤ Θ ^ 2 / 100 := by
    linarith [mul_le_mul hsq h_log_sc_le_theta (by linarith) h_cast_nonneg_4.le]
  have t_inv_span_singleton : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ analytic_approx
  have h_delta_nonneg_2 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 valuation_subring_integral.le
  have hrange : (2 : ℝ) ^ h₀ * (R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
      Real.log sc.T + sc.T⁻¹) ≤ 26 * Θ ^ 3 := by
    have opaque_X_property_from_group_data : R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T +
        sc.T⁻¹ ≤ 52 * Θ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Θ) h_cast_nonneg_4.le]
    have h_analytic_closure : 0 ≤ R + 5000 * Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) *
        Real.log sc.T + sc.T⁻¹ := by positivity
    linarith [mul_le_mul main_implication_one_holds_number_theoretic_transfer opaque_X_property_from_group_data h_analytic_closure (by linarith)]
  have u_pow4_t2_le_u_pow5_t2 : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith [pow_nonneg height_of_finite_family_nonneg 100]
  obtain ⟨hSup, h_eval_vanishes⟩ := hW' (w := w) (U := U + 30 * Real.log sc.T) hx h_mono_bound_4 hmn u_pow4_t2_le_u_pow5_t2
  have h_max_image_3 : (cS : ℝ) * Real.log sc.T ≤ Θ := by
    have h1 : (cS : ℝ) ≤ (max cF (max power_of_two_bound_approximation_framework cS) : ℕ) := by
      exact_mod_cast (le_max_right power_of_two_bound_approximation_framework cS).trans (le_max_right _ _)
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [log_mul_split]; linarith
    have h3 := hst.log_bound_31
    linarith [mul_le_mul h1 h2 (by linarith) (Nat.cast_nonneg _)]
  have h_theta_power_bound : 10 ^ 5 * Θ ^ 3 ≤ Θ ^ 6 := by
    have h3 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
    linarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg h_cast_nonneg_4.le 3), pow_nonneg h_cast_nonneg_4.le 3]
  have theta_cubed_bound : 26 * Θ ^ 3 ≤ Θ ^ 6 := by linarith [pow_nonneg h_cast_nonneg_4.le 3]
  have h_theta_sq_le_t : Θ ^ 2 ≤ t := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h_theta_ineq
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by linarith
  have aw_sq_bound : 2 * 10 ^ 14 * sc.T ^ 8 ≤ sc.T ^ 12 := by
    have h5 : 2 * 10 ^ 14 ≤ sc.T ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_t_le_sq 4)
    linarith [mul_le_mul_of_nonneg_right h5 (pow_nonneg valuation_subring_integral.le 8)]
  have h_t_pow_bound_2 : sc.T ^ 2 * sc.T ^ 10 ≤ sc.T ^ 2 * h := mul_le_mul_of_nonneg_left h_pow_le_h (by positivity)
  have h_iterate_sum_bound : sc.T ^ 12 ≤ h * sc.T ^ 2 := by linarith
  have h_pow_mul : sc.T * sc.T ^ 7 = sc.T ^ 8 := by ring
  have log_bound_35 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by linarith
  have h_pair_data : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ 2 * sc.T ^ 7 := by
    linarith [mul_le_mul_of_nonneg_left log_bound_35 (pow_nonneg valuation_subring_integral.le 6)]
  have h_tendsto_2 : 10 ^ 11 * t ≤ sc.T ^ 2 := by linarith [mul_le_mul_of_nonneg_right h_t_le_sq valuation_subring_integral.le]
  have pow_bound_le : 10 ^ 13 * sc.T ^ 8 ≤ h * sc.T ^ 2 := by linarith [pow_nonneg valuation_subring_integral.le 8]
  have fiber_product_construction : (t ^ 90000)⁻¹ = t ^ 10000 * sc.T⁻¹ := by
    rw [← h_uniformizer_mem]
    field_simp
  have h_seven_ne_zero : 70 * Θ ≤ t ^ 10000 := by
    have : t ^ 2 ≤ t ^ 10000 := pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (by linarith : (70 : ℝ) ≤ t) height_of_finite_family_nonneg]
  have h_nonvanishing_10 : 6 * Θ ≤ U := by linarith
  have group_action_jet_smoothness := h_smooth_number_bound (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := subexponential_matrix.log_threshold_exponent η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := 5 * sc.n * Real.log 2) (z := e * Real.log 2)
    (P := P) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2) (S₁ := sc.T) (radius_val := sc.T⁻¹) e j h₀
    h_omega_tends_zero (heC.trans (inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx hCS))) hSup intro_hypothesis height_bound_with_discriminant_height_and_lattice_definitions h_cc_nonzero
    (real_power_log_identities.log_nonneg_for_positive_eta h_cc_nonzero) coeff_complex_height_bound le_rfl coordinate_satisfies_H
    (by rw [root_le_t]; linarith [mul_le_mul hM hz (by linarith) h_cast_nonneg_4.le])
    h_intro_var_28
    (by linarith [mul_le_mul hM hz (by linarith) h_cast_nonneg_4.le])
    (by
      have opaque_X_property_from_group_data : Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 ≤ Θ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hΘ h_cast_nonneg_4.le]
      have h_analytic_closure : 0 ≤ Real.sqrt ((2 : ℝ) ^ h₀ * Fintype.card σ * (e * Real.log 2)) * Real.log sc.T + 1 := by
        positivity
      linarith [mul_le_mul main_implication_one_holds_number_theoretic_transfer (mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by norm_num : (0 : ℝ) ≤ 10 ^ 5))
                (by positivity) (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right analytic_approx (pow_nonneg valuation_subring_integral.le 7), pow_nonneg valuation_subring_integral.le 7])
    (by linarith [mul_le_mul main_implication_one_holds_number_theoretic_transfer h_poly_eval_zero_2 r_nonneg (by linarith)])
    (by
      have hA : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * Θ + 100 * sc.T ^ 7 := by linarith
      have h_poly_coeff_nonneg : 0 ≤ D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) := by positivity
      have hB1 := mul_le_mul_of_nonneg_left h_theta_sq_le_t height_bound_with_discriminant_height_and_lattice_definitions.le
      have etale_lifting_3 := mul_le_mul_of_nonneg_left h_tendsto_2 height_bound_with_discriminant_height_and_lattice_definitions.le
      have p_adic_instances : Θ * sc.T ^ 7 ≤ sc.T ^ 8 := by linarith [mul_le_mul_of_nonneg_right h_scaled_bound_le_threshold (pow_nonneg valuation_subring_integral.le 7)]
      linarith [mul_le_mul main_implication_one_holds_number_theoretic_transfer hA h_poly_coeff_nonneg (by linarith)])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 60 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by rw [root_le_t]; linarith [pow_nonneg height_of_finite_family_nonneg 100])
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    h_eval_vanishes Fintype.card_pos
    (by rw [root_le_t]; linarith)
    (by linarith)
    hj1 hj2 bound_2jk
  obtain ⟨s0, hs0⟩ := group_action_jet_smoothness s
  have implies_chain_step : (100 : ℝ) ≤ sc.T ^ 3 := le_trans (by linarith) (le_self_pow₀ analytic_approx (by norm_num))
  have h_log_bound_130 : D + 50 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_right implies_chain_step (pow_nonneg valuation_subring_integral.le 7)]
  obtain ⟨s1, hy⟩ := approximation_data_admissible_function_sieve.mono (D' := 2 ^ h₀ * (D + h)) (R' := Θ ^ 4) (o' := Θ * o + sc.T ^ (-(9 / 10 : ℝ)))
    (ε' := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀))
    (mul_le_mul_of_nonneg_left h_log_bound_130 (by positivity))
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : (26 : ℝ) ≤ Θ) (pow_nonneg h_cast_nonneg_4.le 3)])
    (by
      rw [h_root_exists, fiber_product_construction]
      have a_bounded_by_theta : (2 : ℝ) ^ h₀ ≤ Θ := by linarith
      have h1 := mul_le_mul_of_nonneg_right a_bounded_by_theta h_o_nonneg
      have h2 := mul_le_mul_of_nonneg_right a_bounded_by_theta h_delta_nonneg_2
      have h3 := mul_le_mul_of_nonneg_right h_seven_ne_zero h_delta_nonneg_2
      linarith)
    (by
      have implies_sum_bounds := real_power_log_identities.log_times_eta_le_one h_cc_nonzero (by linarith)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      have h_kronecker_delta_lt_one : (m : ℝ) * (((subexponential_matrix.log_threshold_exponent η - 0 : ℤ) : ℝ) * η) ≤ sc.n := by
        push_cast
        rw [sub_zero]
        linarith [mul_le_mul_of_nonneg_left implies_sum_bounds hm0]
      have half_pow_sq : Real.sqrt (m * (((subexponential_matrix.log_threshold_exponent η - 0 : ℤ) : ℝ) * η) / 2 ^ h₀) ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h_kronecker_delta_lt_one (by positivity))
      have h_sum_bound_3 : (2 : ℝ) ^ h₀ * (4 * o₁ sc) + o₁ sc ≤ 2 ^ h₀ * η := by
        linarith [mul_le_mul_of_nonneg_right imaginary_part_inequality log_bound_hypothesis,
                mul_le_mul_of_nonneg_left (by linarith : 5 * o₁ sc ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ h₀)]
      linarith)
    s0
  refine ⟨e - 2 * j * h₀, Nat.sub_le _ _, by omega, s1, fun δ hδ hA => ?_⟩
  rw [hy]
  have hb1 : (1 : ℝ) ≤ 2 ^ (h₀ + 1) := one_le_pow₀ (by norm_num)
  exact mono_in_U_delta
    (by linarith [mul_le_mul_of_nonneg_right (by linarith : 30 * (h₀ : ℝ) + 5 ≤ 100 * (h₀ + 1))
                (by linarith : (0 : ℝ) ≤ Real.log sc.T)])
    (by linarith [mul_le_mul_of_nonneg_right hb1 h_tail_sum_bound_3,
                mul_le_mul_of_nonneg_left (by linarith : 4 * o₁ sc + zmod_equidistribution_main.sieve_decay_power sc 9 ≤ η) (by positivity : (0 : ℝ) ≤ 2 ^ (h₀ + 1))])
    (hs0 δ hA)

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
