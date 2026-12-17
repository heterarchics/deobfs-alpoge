module
public import Proofs.complexity_bound_proof
public import Proofs.locality_smoothed_measure
public import Proofs.carry_truncation_partition
public import Proofs.evaluation_map_cardinality
public import Proofs.bounded_integer_existence
public import Proofs.good_exponent_existence
public import Proofs.valuation_ordering_property
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.pairing_pattern_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem power_root_bound_general {Θ T : ℝ} (hΘ : 1 ≤ Θ) {c k n : ℕ} (hn : 0 < n) (hk : k * n ≤ c)
    (h : Θ ^ c ≤ T) : Θ ^ k ≤ T ^ (1 / (n : ℝ)) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  have h1 : Θ ^ k = ((Θ ^ k) ^ n) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (Θ ^ k) n, ← Real.rpow_mul h0, mul_one_div_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hΘ hk).trans h

theorem large_theta_polynomial_inequalities {Θ : ℝ} (h : 100 ≤ Θ) :
    2 * Θ ≤ Θ ^ 2 ∧ Θ * (2 * Θ) ≤ Θ ^ 3 ∧ 2 * (Θ + Θ) ≤ Θ ^ 2 ∧ Θ * Θ ≤ Θ ^ 3 := by
  have h1 := mul_nonneg (sq_nonneg Θ) (sub_nonneg.2 h)
  exact ⟨by nlinarith, by nlinarith [sq_nonneg Θ], by nlinarith, by nlinarith [sq_nonneg Θ]⟩

theorem main_sieve_bound_theorem (hTS : main_complexity_bound_statement) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ,
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → zmod_equidistribution_main.sieve_condition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ), kl ≤ i₀ → i₀ + uniform_zero_bound ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q q' : ℕ) [NeZero q] [NeZero q']
      (Y : option_int_type → approximation_data_field_sieve_construction w (index_type_sieve_approximation_main_theorems G κ m → ZMod q)) (ρ : option_int_type → ℕ),
      (Fintype.card G : ℝ) ≤ sc.T → (∀ v, (ρ v : ℝ) ≤ Θ) → (q' : ℝ) ≤ q → Real.log q ≤ Θ →
      (Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ) ≤ Θ →
    ∀ (Rx : ℕ) (o : ℝ),
      (∀ i : Fin 3, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i))
        (sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ m => q') (example_values i) (ρ (example_values i) : ℝ≥0) (Y (example_values i)))) (Rx / ϖ) o) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
      ((C : ℝ) / ε) ^ (2 * m) * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : index_type_sieve_approximation_main_theorems G κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound (α.1.2, α.2)), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le (zmod_shift_add (q := fun _ => N₁)) (scaled_combination_filter ϖ Rx fun v => sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ m => q') v (ρ v : ℝ≥0) (Y v))
        (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle (5 * m + triple_weighted_sum_sieve_approximation_main_theorems fun v => (ρ v : ℝ≥0)))
          (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)))
        (C₀ * (C * m ^ 3 * √ε + zmod_equidistribution_main.sieve_decay_power sc 5 + o + zmod_equidistribution_main.sieve_decay_power sc 7) * √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m))) := by
  classical
  obtain ⟨c₀, h_intro_epsilon⟩ := hTS
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨lattice_refinement_existence_complex_analytic_geometry, pair_zmod_function_space, scalar_multiple_of_set_sequence, hT⟩ := h_intro_epsilon ce hce
  obtain ⟨galois_descent_framework, h_descent, cN, hN⟩ := sieve_construction_estimates.asymptotic_existence_and_bound_estimates.existence_of_bounded_integer pair_zmod_function_space scalar_multiple_of_set_sequence
  refine ⟨lattice_refinement_existence_complex_analytic_geometry, max pair_zmod_function_space ⌈galois_descent_framework⌉₊, scalar_multiple_of_set_sequence + cN + pair_zmod_function_space + 3000, ?_⟩
  intro w sc g parameter_constraints_main h_extra_27 h_beta_in_g h_pow_le_17 he h_omega_tends_zero ε Θ m κ hε0 epsilon_minus_one_mem hη hκ hm1 hmn h_m_le_theta kappa_le_theta h_param_16 h_intro_35 h_theta_ge_100 h_c_le_theta h_scaled_bound_le_threshold ϖ i₀ kl uniform_zero_bound
    exists_compatible_beta hi₀ hϖ h_coeff_integrality kl_lower_bound G _ _ _ q q' _ _ Y ρ subordinate_pair aeval_rho_eq approximation_bound_4 h_log_inverse_eq h_card_bound_59 Rx o h_coeff_filter N₁ _ h_bound_6 h_beta_exists ζ hζ
  set C : ℕ := max pair_zmod_function_space ⌈galois_descent_framework⌉₊ with h_c_def_3
  set c : ℕ := scalar_multiple_of_set_sequence + cN + pair_zmod_function_space + 3000 with h_c_def_4
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have pair_zmod_le_c : (pair_zmod_function_space : ℝ) ≤ C := by exact_mod_cast le_max_left _ _
  have h_bound_38 : galois_descent_framework ≤ (C : ℝ) := (Nat.le_ceil galois_descent_framework).trans (by exact_mod_cast le_max_right _ _)
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_extra_27.2.2.1
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ beta_in_t).trans h_beta_in_g
  have field_setup_downward : integral_section_main scalar_multiple_of_set_sequence sc g sc.T := additive_combinatorics_sieve.integral_section_main.property_downward_in_c h_extra_27 analytic_approx (by omega)
  have h_decay_bound : (g.β * sc.T) ^ scalar_multiple_of_set_sequence ≤ sc.G := (pow_le_pow_right₀ beta_in_t (by omega)).trans h_beta_in_g
  have h_pow_le_2 : sc.G ^ scalar_multiple_of_set_sequence ≤ sc.ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans h_pow_le_17
  have theta_le_sc : Θ ^ scalar_multiple_of_set_sequence ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold
  have h_kappa_ge_one : 1 ≤ κ := by
    rw [hκ]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.2 (by positivity))
  have h_one_le_n_3 : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hcast : ((κ * m : ℕ) : ℝ) ^ (2 * (C : ℝ)) = ((κ : ℝ) * m) ^ (2 * C) := by
    rw [show (2 * (C : ℝ)) = ((2 * C : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast
    ring
  obtain ⟨N, hN1, n_theta_pow_le_q, term_xcommr, hNB, h_divides, term_kndtqx⟩ := hN (C : ℝ) h_bound_38 c (by omega) sc.T ε κ m N₁ q' h_sc_lower_bound hε0 epsilon_minus_one_mem
    hm1 h_kappa_ge_one h_one_le_n_3 (by rw [hcast]; exact_mod_cast h_bound_6) (by exact_mod_cast h_beta_exists)
  haveI : NeZero N := ⟨by omega⟩
  have log_bound_26 : Real.log N ≤ Θ := by
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log valuation_bound_submodule_2 (n_theta_pow_le_q.trans approximation_bound_4)).trans h_log_inverse_eq
  obtain ⟨𝓔, -, hinj, log_height_upper_bound_height_bounds_and_monotonicity, cubic_diophantine_bound_for_helper_fn⟩ := hT w sc g parameter_constraints_main field_setup_downward h_decay_bound h_pow_le_2 he h_omega_tends_zero ε Θ m κ hε0 epsilon_minus_one_mem hη hκ hm1 hmn h_m_le_theta
    kappa_le_theta h_param_16 h_intro_35 h_theta_ge_100 (pair_zmod_le_c.trans h_c_le_theta) theta_le_sc ϖ i₀ kl uniform_zero_bound exists_compatible_beta hi₀ hϖ h_coeff_integrality kl_lower_bound N term_xcommr log_bound_26
  have exp_nilpotent_intertiner : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4.le; positivity)
  have h_exists_element : (2 / 5 : ℝ) ≤ ϖ := by
    have : (1 : ℝ) ≤ g.β * Real.exp (i₀ * g.η) := one_le_mul_of_one_le_of_one_le one_le_exp_beta exp_nilpotent_intertiner
    rw [hϖ]
    linarith
  have h_theta_le_t : Θ ^ pair_zmod_function_space * 100 ≤ sc.T := by
    have h1 : Θ ^ pair_zmod_function_space * Θ ≤ sc.T := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold
    have h2 : (0 : ℝ) ≤ Θ ^ pair_zmod_function_space := by positivity
    exact (mul_le_mul_of_nonneg_left h_theta_ge_100 h2).trans h1
  have h_varpi_ne_zero : (0 : ℝ) ≤ ϖ := ϖ.2
  have h_open_condition : 40 ≤ (ϖ : ℝ) * sc.T := by linarith [mul_le_mul h_exists_element h_sc_lower_bound (by norm_num) h_varpi_ne_zero]
  have hR1 : (ϖ : ℝ) * Θ ^ pair_zmod_function_space ≤ (⌈(ϖ : ℝ) * Θ ^ pair_zmod_function_space⌉₊ : ℕ) := Nat.le_ceil _
  have valuation_compat : ((⌈(ϖ : ℝ) * Θ ^ pair_zmod_function_space⌉₊ : ℕ) : ℝ) ≤ ϖ * sc.T := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * Θ ^ pair_zmod_function_space by positivity)
    have h3 : (ϖ : ℝ) * (Θ ^ pair_zmod_function_space * 100) ≤ ϖ * sc.T := mul_le_mul_of_nonneg_left h_theta_le_t h_varpi_ne_zero
    linarith [h1, h3, h_open_condition]
  obtain ⟨-, -, -, bound_monotone_exponent⟩ := cubic_diophantine_bound_for_helper_fn _ hR1 valuation_compat
  have hM1 : (1 : ℝ) ≤ √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ) := by
    haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos
  have tail_sum_nonneg_4 : (0 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := power_root_bound_general h_defect_lower_bound (k := 3) (n := 1000) (by norm_num) (by omega) h_scaled_bound_le_threshold
    convert this using 2 <;> norm_num
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have := power_root_bound_general h_defect_lower_bound (k := 2) (n := 100) (by norm_num) (by omega) h_scaled_bound_le_threshold
    convert this using 2 <;> norm_num
  have theta_plus_four_le : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold
  obtain ⟨combined_param_result, h_theta_ineq_2, h_isomorphism, h_third_3⟩ := large_theta_polynomial_inequalities h_theta_ge_100
  have hM : (Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ((mul_le_mul_of_nonneg_right h_card_bound_59 (by linarith)).trans h_theta_ineq_2).trans theta_cubed_bound
  have hr : ∀ v, (m : ℝ) + (ρ v : ℝ) ≤ sc.T := fun v => by linarith [aeval_rho_eq v]
  have hS : Real.log (∏ _α : index_type_sieve_approximation_main_theorems G κ m, (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ theta_cubed_bound
    have h_last_bound_3 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have h1 : (Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul h_card_bound_59 h_log_inverse_eq h_last_bound_3 (by linarith)
    linarith
  have hΛ : 2 * (Θ + Θ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith
  have infimum_related_value : ∀ v, matrix_word_data.valuation_ordering_property (sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (Real.log (∏ _α : index_type_sieve_approximation_main_theorems G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    refine matrix_word_data.monotone_predicate_height_bounds_3 (sieve_equidistribution.transformed_Y_spread_bound (q' := fun _ : index_type_sieve_approximation_main_theorems G κ m => q') v (ρ v : ℝ≥0) (Y v) le_rfl) ?_ le_rfl
    push_cast
    linarith [aeval_rho_eq v]
  have hle : ∀ v, Le (lift_residue_map 𝓔 N) (sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction (ρ v : ℝ≥0) id (make_filter_object (w := w) m v (lifted_eval 𝓔 N)))
      (zmod_equidistribution_main.sieve_decay_power sc 5 * √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ)) := fun v =>
    matrix_word_data.le_monotone_in_delta (evaluation_map_loc_pushforward.lower_bound_le_quantitative_estimate h_omega_tends_zero v 𝓔 N _ Θ hinj log_height_upper_bound_height_bounds_and_monotonicity hNB approximation_bound_4 h_log_inverse_eq h_theta_ge_100 (ρ v)
      (aeval_rho_eq v) (hr v) hM (Y v)) (le_mul_of_one_le_right tail_sum_nonneg_4 hM1)
  have h_norm_nonzero : (0 : ℝ) ≤ 2 * (Θ + Θ) := by linarith
  let example_pred : option_int_type → Prop := fun v => ∃ i : Fin 3, example_values i = v
  let x : option_int_type → approximation_data_field_sieve_construction w (∀ _ : index_type_sieve_approximation_main_theorems G κ m, ZMod q') := fun v =>
    if example_pred v then sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ m => q') v (ρ v : ℝ≥0) (Y v) else matrix_word_data.zero_2
  have hxB : ∀ i : Fin 3, x (example_values i) =
      sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ m => q') (example_values i) (ρ (example_values i) : ℝ≥0) (Y (example_values i)) :=
    fun i => if_pos ⟨i, rfl⟩
  have h_j_related : ∀ v, matrix_word_data.valuation_ordering_property (x v) (Real.log (∏ _α : index_type_sieve_approximation_main_theorems G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    by_cases boolean_component_weight : example_pred v
    · have hxv : x v = sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos boolean_component_weight
      rw [hxv]
      exact infimum_related_value v
    · have hxv : x v = matrix_word_data.zero_2 := if_neg boolean_component_weight
      rw [hxv]
      intro X X' _ _ τ _ _ _
      simp only [matrix_word_data.zero_2, dist_self, zero_add]
      exact mul_nonneg h_norm_nonzero (by unfold sqrt_three_tau_power_plus_tau_h; positivity)
  have hle' : ∀ v, Le (lift_residue_map 𝓔 N) (x v)
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction (ρ v : ℝ≥0) id (make_filter_object (w := w) m v (lifted_eval 𝓔 N)))
      (zmod_equidistribution_main.sieve_decay_power sc 5 * √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ)) := by
    intro v
    by_cases boolean_component_weight : example_pred v
    · have hxv : x v = sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos boolean_component_weight
      rw [hxv]
      exact hle v
    · have hxv : x v = matrix_word_data.zero_2 := if_neg boolean_component_weight
      rw [hxv]
      refine ⟨(hle v).1, fun A X _ => ?_⟩
      simp only [matrix_word_data.zero_2, dist_self]
      exact mul_nonneg tail_sum_nonneg_4 (Real.sqrt_nonneg _)
  have coeff_in_filter_shifted_2 : ∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (x v)) (Rx / ϖ) o := by
    intro v
    by_cases boolean_component_weight : example_pred v
    · obtain ⟨i, rfl⟩ := boolean_component_weight
      rw [hxB i]
      exact h_coeff_filter i
    · have hxv : x v = matrix_word_data.zero_2 := if_neg boolean_component_weight
      rw [hxv]
      intro X hX
      obtain ⟨u, -, hu⟩ := h_coeff_filter 0 X hX
      refine ⟨0, entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.zero_is_bounded_equidistribution_approximation (by positivity), ?_⟩
      have h0 : (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (∀ _ : index_type_sieve_approximation_main_theorems G κ m, ZMod q'))).Y X = 0 := by
        simp [approximation_data_field_sieve_construction.smul, matrix_word_data.zero_2]
      rw [h0, dist_self]
      exact dist_nonneg.trans hu
  have hx := bound_monotone_exponent G (fun _ => q') x ρ (zmod_equidistribution_main.sieve_decay_power sc 5) (Real.log (∏ _α : index_type_sieve_approximation_main_theorems G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0
    subordinate_pair hS hΛ aeval_rho_eq (fun _ => hNB) h_j_related Rx o coeff_in_filter_shifted_2 hle' N₁ h_divides term_kndtqx ζ hζ
  have h_hom_bound : scaled_combination_filter ϖ Rx x = scaled_combination_filter ϖ Rx fun v => sieve_equidistribution.indicator_map (fun _ : index_type_sieve_approximation_main_theorems G κ m => q') v (ρ v : ℝ≥0) (Y v) := by
    unfold scaled_combination_filter
    simp only [hxB]
  rw [h_hom_bound] at hx
  refine matrix_word_data.le_monotone_in_delta hx ?_
  have h1 : (pair_zmod_function_space : ℝ) * m ^ 3 * √ε ≤ (C : ℝ) * m ^ 3 * √ε := by gcongr
  have omega1_relation : (0 : ℝ) ≤ √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) omega1_relation

end spectral_character_approximation.pairing_pattern_structure
