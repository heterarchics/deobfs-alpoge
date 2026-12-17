module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.modular_approximation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem sc9_nonneg (sc : sieve_parameter_context) (k : ℕ) : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc k := by
  unfold zmod_equidistribution_main.sieve_decay_power
  exact Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _

theorem monotone_1_le_5 (sc : sieve_parameter_context) : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  unfold zmod_equidistribution_main.sieve_decay_power
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.sc_T_lower_bound]) (by norm_num)

theorem growth_bound_main_variance_and_approximation_bounds (sc : sieve_parameter_context) : sc.T ^ (1 / 2000 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  unfold zmod_equidistribution_main.sieve_decay_power
  rw [← Real.rpow_add valuation_subring_integral, ← Real.rpow_mul_natCast valuation_subring_integral.le]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem bounded_by_main_variance_and_approximation_bounds {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {τ hh : ℝ} (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-2 : ℝ))
    (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ hh) (h_mem_t : hh ≤ sc.T) : sqrt_three_tau_power_plus_tau_h τ hh ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_sixteen_le_t : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  clear hT
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow g_nonzero_tau hτ (by norm_num)
      _ = sc.T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h2 : τ * hh ≤ sc.T ^ (-2 : ℝ) * sc.T := mul_le_mul hτ h_mem_t height_bound_with_discriminant_height_and_lattice_definitions (by positivity)
  have h3 : sc.T ^ (-2 : ℝ) * sc.T = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one valuation_subring_integral.ne']; norm_num
  have h4 : sc.T ^ (-(3 : ℝ) / 2) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have pow_k_eq_16 : (4 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h_sixteen_le_t (by norm_num)
    have e : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5 : 4 * sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(1 : ℝ) / 2) := by
    have e : sc.T ^ (-(1 : ℝ) / 2) = sc.T ^ (1 / 2 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right pow_k_eq_16 (by positivity)
  have reduction_coordinate_height_dichotomy : sc.T ^ (-(1 : ℝ) / 2) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 ^ 2 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_mul_natCast valuation_subring_integral.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h7 : 3 * τ ^ ((3 : ℝ) / 4) + τ * hh ≤ zmod_equidistribution_main.sieve_decay_power sc 5 ^ 2 := by linarith
  unfold sqrt_three_tau_power_plus_tau_h
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * hh) ≤ Real.sqrt (zmod_equidistribution_main.sieve_decay_power sc 5 ^ 2) := Real.sqrt_le_sqrt h7
    _ = zmod_equidistribution_main.sieve_decay_power sc 5 := Real.sqrt_sq (sc9_nonneg sc 5)

theorem power_bound_via_large_exponent {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 2000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 2000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h2 : Θ ^ (2000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4]; norm_num
      _ ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

theorem beta_root_bound {c : ℕ} (hc : 2000 ≤ c) {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} (hN : large_params_struct h η β r k₀)
    (hR : main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0) :
    (total_step_count β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one analytic_approx
  have hr : (2 * r : ℝ) ≤ ceiling_step_count β r := by
    have hβ := hN.beta_pos_x
    have hβ' := hN.beta_bound_4
    have h_div_le_self : 60 * (r : ℝ) / β ≤ ceiling_step_count β r := Nat.le_ceil _
    have : 2 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; nlinarith
    linarith
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have hΘ : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := power_bound_via_large_exponent analytic_approx hc hR.env.theta_power_bound_5
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have e : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) = (10 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have eval_sum_result : (2 : ℝ) ≤ (10 : ℝ) ^ (5 / 2 : ℝ) :=
      le_trans (by norm_num) (Real.self_le_rpow_of_one_le (by norm_num) (by norm_num))
    linarith
  clear hT
  have e : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have h_right_ne_zero := hR.ceiling_step_bound
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
  rw [hρ, e]
  nlinarith

theorem square_le_implies_le {x box_combined_bound T M : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : x ^ 2 ≤ box_combined_bound * T ^ (1 / 1000 : ℝ) * M) :
    x ≤ Real.sqrt |box_combined_bound| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
  have e : Real.sqrt (T ^ (1 / 1000 : ℝ)) = T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT]; norm_num
  have h' : x ^ 2 ≤ |box_combined_bound| * T ^ (1 / 1000 : ℝ) * M :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hM)
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (|box_combined_bound| * T ^ (1 / 1000 : ℝ) * M) := Real.sqrt_le_sqrt h'
    _ = Real.sqrt |box_combined_bound| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _), e]

theorem sieve_error_term_bounds {A P S frame_param δ ε t bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 M box_combined_bound admissible_sublattice galois_descent_framework : ℝ}
    (hcone : A ^ 2 - A * δ - P * ε ≤ frame_param) (hS : S ^ 2 ≤ A ^ 2 + galois_descent_framework * nonzero_weight_existence_main_implication_chains_2 ^ 2 * M)
    (h_poly_coeff_nonneg : 0 ≤ A) (hA : A ≤ Real.sqrt |box_combined_bound| * t * Real.sqrt M) (hP0 : 0 ≤ P)
    (hP : P ≤ 3 * (Real.sqrt |box_combined_bound| * t * Real.sqrt M)) (h_delta_nonneg_3 : 0 ≤ δ) (hδ : δ ≤ 2 * bounded_height_and_index_main_implication * Real.sqrt M + 12 * bounded_height_and_index_main_implication)
    (hε0 : 0 ≤ ε) (hε : ε ≤ |admissible_sublattice| * bounded_height_and_index_main_implication * Real.sqrt M) (height_of_finite_family_nonneg : 0 ≤ t) (h_e_sq_le_iterate : 0 ≤ bounded_height_and_index_main_implication) (hte : t * bounded_height_and_index_main_implication ≤ nonzero_weight_existence_main_implication_chains_2 ^ 2)
    (omega1_relation : 0 ≤ M) (hMs : Real.sqrt M ≤ M) :
    S ^ 2 - (|galois_descent_framework| + 14 * Real.sqrt |box_combined_bound| + 3 * Real.sqrt |box_combined_bound| * |admissible_sublattice|) * nonzero_weight_existence_main_implication_chains_2 ^ 2 * M ≤ frame_param := by
  set q := Real.sqrt |box_combined_bound| with hq
  set m := Real.sqrt M with hm
  have zero_character_bounded_denominator : 0 ≤ q := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmm : m * m = M := Real.mul_self_sqrt omega1_relation
  have a_delta_bound : A * δ ≤ 14 * q * nonzero_weight_existence_main_implication_chains_2 ^ 2 * M := by
    have s1 : A * δ ≤ (q * t * m) * (2 * bounded_height_and_index_main_implication * m + 12 * bounded_height_and_index_main_implication) :=
      mul_le_mul hA hδ h_delta_nonneg_3 (by positivity)
    have s2 : (q * t * m) * (2 * bounded_height_and_index_main_implication * m + 12 * bounded_height_and_index_main_implication) = q * (t * bounded_height_and_index_main_implication) * (2 * (m * m) + 12 * m) := by ring
    have main_theorem_chain_2_main_implication_chains : 2 * (m * m) + 12 * m ≤ 14 * M := by rw [hmm]; linarith
    have main_theorem_chain_3_main_implication_chains : q * (t * bounded_height_and_index_main_implication) * (2 * (m * m) + 12 * m) ≤ q * (t * bounded_height_and_index_main_implication) * (14 * M) :=
      mul_le_mul_of_nonneg_left main_theorem_chain_2_main_implication_chains (by positivity)
    have hypotheses_implication_chain : q * (t * bounded_height_and_index_main_implication) * (14 * M) ≤ q * nonzero_weight_existence_main_implication_chains_2 ^ 2 * (14 * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte zero_character_bounded_denominator) (by positivity)
    nlinarith
  have hPε : P * ε ≤ 3 * q * |admissible_sublattice| * nonzero_weight_existence_main_implication_chains_2 ^ 2 * M := by
    have s1 : P * ε ≤ (3 * (q * t * m)) * (|admissible_sublattice| * bounded_height_and_index_main_implication * m) := mul_le_mul hP hε hε0 (by positivity)
    have s2 : (3 * (q * t * m)) * (|admissible_sublattice| * bounded_height_and_index_main_implication * m) = 3 * q * |admissible_sublattice| * (t * bounded_height_and_index_main_implication) * (m * m) := by ring
    have main_theorem_chain_2_main_implication_chains : 3 * q * |admissible_sublattice| * (t * bounded_height_and_index_main_implication) * (m * m) ≤ 3 * q * |admissible_sublattice| * nonzero_weight_existence_main_implication_chains_2 ^ 2 * (m * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte (by positivity)) (by positivity)
    rw [hmm] at s2 main_theorem_chain_2_main_implication_chains
    linarith
  have h_c0_le_n : galois_descent_framework * nonzero_weight_existence_main_implication_chains_2 ^ 2 * M ≤ |galois_descent_framework| * nonzero_weight_existence_main_implication_chains_2 ^ 2 * M := by
    have : 0 ≤ nonzero_weight_existence_main_implication_chains_2 ^ 2 * M := by positivity
    nlinarith [le_abs_self galois_descent_framework]
  nlinarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds
