module
public import Proofs.sieve_error_transitivity
public import Proofs.uniform_approximation_bound_2
public import Proofs.multicomplex_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def main_sieve_estimate_prop : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z : ℝ} {R₀ : ℕ} {Θ h_real_value US zc : ℝ} {ε : ℝ},
    large_params_struct h η β r k₀ → zmod_equidistribution_main.sieve_condition sc →
    ∀ s : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val → Real.log q ≤ z → h_real_value ≤ Real.log q → 1 ≤ z →
    scaled_height h * total_step_count β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) + C * Real.sqrt (ceiling_step_count β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁ → total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10 →
    main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.field_sieve_data sc q ((local_embedding α).iterative_join h η),
      corner_distance_structure s.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc q' ((apply_scaled_map (β := β) h η local_embedding x).iterative_join h η),
        corner_distance_structure (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J' x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
          ((C * ε + C * zmod_equidistribution_main.sieve_decay_power sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (ceiling_step_count β r + 1) * o + C * radius_val) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) + C * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val) + 1 / (scaled_height h * total_step_count β r) + zmod_equidistribution_main.sieve_decay_power sc 7))

set_option maxHeartbeats 800000 in
theorem main_sieve_estimate_proved : main_sieve_estimate_prop := by
  obtain ⟨c₁, C₁, hI⟩ := sieve_error_bound_statement_main_sieve_estimate_3
  obtain ⟨C₂, hC₂, hL⟩ := pairwise_approximation.uniform_constant_C_for
  refine ⟨max c₁ 2000, 4 * C₂ + max C₁ 0 + 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z R₀ Θ h_real_value US zc ε
    hN hT s hq h_witness_7 h_matrix_eq hz h_w_le_u coordinate_satisfies_H hR₀ h_main_result_11 hS₁ hD parameter_constraints_main frobenius_power_eq J hε J'
  set C : ℝ := 4 * C₂ + max C₁ 0 + 10 with hC
  have h_c1_le_c : C₁ ≤ C := by have := le_max_left C₁ 0; linarith
  have h_c2_le_c : C₂ ≤ C := by have := le_max_right C₁ 0; linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have special_elem_exists := parameter_constraints_main.env
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) special_elem_exists.t_upper_bound
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by rw [hρ]; have := (Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ _); linarith
  have ht : (0 : ℝ) < scaled_height h * total_step_count β r := mul_pos (by unfold scaled_height; linarith) (by linarith)
  set t : ℝ≥0 := Real.toNNReal (scaled_height h * total_step_count β r) with h_t_def_2
  have log_bound_32 : (t : ℝ) = scaled_height h * total_step_count β r := Real.coe_toNNReal _ ht.le
  have h_t_pos : 0 < t := Real.toNNReal_pos.mpr ht
  have existence_special_eigenvector : good_point_condition_predicate_height_bounds three_point_finset (0, 1) := ⟨by simp, fun v => by fin_cases v <;> norm_num [three_point_finset]⟩
  obtain ⟨X₀, -, -, h_x_nonneg, -⟩ := exists_power_r_divisors (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have epsilon_le_eps_mul : 0 ≤ ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := le_trans dist_nonneg (hε X₀ h_x_nonneg)
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := s.rat X₀ h_x_nonneg
    exact le_trans dist_nonneg hu
  have hδr : 0 ≤ radius_val := le_trans (by have := h_matrix_eq.h_height_lower_bound_2; positivity) h_matrix_eq.delta_lower_bound
  have hW : (Fintype.card (integral_section_main Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * (ceiling_step_count β r + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (ceiling_step_count β r + 1)), Fintype.card_fin]; push_cast; ring
  have h_quotient_norm_sq : Real.sqrt (Fintype.card (integral_section_main Φ β r)) =
      Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt (ceiling_step_count β r + 1) := by
    rw [hW, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h_thickening_subset : 0 ≤ ε * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [h_quotient_norm_sq, ← mul_assoc]; exact mul_nonneg epsilon_le_eps_mul (Real.sqrt_nonneg _)
  have hwt : ∀ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ) ≤ 1 := by
    intro l
    have : normalized_level_factor β r l ≤ 1 := by
      unfold normalized_level_factor
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (show ceiling_step_count β r - (l : ℕ) + r ≤ total_step_count β r by unfold total_step_count; omega)
    exact_mod_cast this
  have e_x_times_x_minus_one : Real.sqrt (∑ l : Fin (ceiling_step_count β r + 1),
      ((normalized_level_factor β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2) ≤
      ε * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨h_thickening_subset, ?_⟩
    calc ∑ l : Fin (ceiling_step_count β r + 1), ((normalized_level_factor β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2
        ≤ ∑ _l : Fin (ceiling_step_count β r + 1), (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (NNReal.coe_nonneg _) (hwt l))
      _ = (ε * Real.sqrt (Fintype.card (integral_section_main Φ β r))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hW]
          push_cast; ring
  have hw : corner_distance_structure (lift_scaled_box (β := β) s.y) (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (ε * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
    have h0 : corner_distance_structure (lift_scaled_box (β := β) s.y) (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) _ :=
      corner_distance_structure.preimage_2 _ (corner_distance_structure.iInf_mem_x fun l : Fin (ceiling_step_count β r + 1) => corner_distance_structure.smul (normalized_level_factor β r l) hε)
    intro X hX
    exact (h0 X hX).trans e_x_times_x_minus_one
  have h_delta_bound_3 : (total_step_count β r : ℝ) ≠ 0 := by linarith
  have h_witness_5 : ∀ i : Fin 3, corner_distance_structure (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) s.y))
      (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (ε * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
    intro i
    have h3 := corner_distance_structure.smul ((total_step_count β r : ℝ≥0)⁻¹)
      (sieve_equidistribution.transform_preserves_approximation (q' := fun _ : integral_section_main Φ β r => q') (some (three_point_finset i)) (2 * r : ℝ≥0)
        (corner_distance_structure.smul (total_step_count β r : ℝ≥0) hw))
    intro X hX
    refine (h3 X hX).trans (le_of_eq ?_)
    push_cast
    exact inv_mul_cancel_left₀ h_delta_bound_3 _
  set R₀' : ℕ := max R₀ (⌈scaled_height h * total_step_count β r * sc.G ^ 2⌉₊ + 2) with h_r0_upper_bound
  have bound_applied : R₀ ≤ R₀' := le_max_left _ _
  have h_mem_t : 100 ≤ h * sc.T := by nlinarith
  have term_pfijol : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by have := le_max_right c₁ 2000; omega)) special_elem_exists.threshold_bound_5
  have h_scale_lower : 100 * (h * sc.T) ≤ sc.G :=
    calc 100 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
          mul_le_mul_of_nonneg_right h_mem_t (by linarith)
      _ = (h * sc.T) ^ 2 := by ring
      _ ≤ sc.G := term_pfijol
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith
  have h_right_ne_zero : (r : ℝ) ≤ ceiling_step_count β r := by
    unfold ceiling_step_count
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hN.beta_pos_x]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have := mul_le_mul_of_nonneg_left hN.beta_bound_4 hr0
    linarith
  have h_defect_lower_bound : 1 ≤ Θ := le_trans (by linarith) parameter_constraints_main.ceiling_step_bound
  have h_scaled_bound_le_threshold : Θ ≤ sc.T :=
    le_trans (le_self_pow₀ h_defect_lower_bound (by have := le_max_right c₁ 2000; omega)) special_elem_exists.theta_power_bound_5
  have theta_pow_le_t : Θ ^ (2000 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ h_defect_lower_bound (le_max_right c₁ 2000)) special_elem_exists.theta_power_bound_5
  have last_arg : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ Θ := by linarith
    have e : (1 / 2000 : ℝ) = ((2000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e]
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) theta_pow_le_t (by positivity)
  have h_rpow_exponent_le : 2 * Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := parameter_constraints_main.U_at_least_100
    have h2 := parameter_constraints_main.u_upper_bound
    have h3 := parameter_constraints_main.us_le_sc_bound
    have h4 := parameter_constraints_main.kappa_z_bound
    have h5 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
    linarith
  have h_a_eq_rho_a_prime : scaled_height h * total_step_count β r ≤ 5 * (h * sc.T) := by
    rw [hρ]; unfold scaled_height
    have hx : (ceiling_step_count β r : ℝ) + 2 * r ≤ 3 * sc.T := by linarith [parameter_constraints_main.ceiling_step_bound]
    have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ h)
    linarith
  have hR1 : scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [h_r0_upper_bound, Nat.cast_max]
    refine le_max_of_le_right ?_
    push_cast
    linarith [Nat.le_ceil (scaled_height h * total_step_count β r * sc.G ^ 2)]
  have valuation_compat : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [h_r0_upper_bound, Nat.cast_max]
    have h_implication : sc.G ≤ sc.G ^ 4 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
    refine max_le (by linarith) ?_
    push_cast
    have hx0 : 0 ≤ scaled_height h * total_step_count β r * sc.G ^ 2 := by positivity
    have := Nat.ceil_lt_add_one hx0
    have ha : scaled_height h * total_step_count β r ≤ sc.G := by linarith
    have hx1 : scaled_height h * total_step_count β r * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have field_descent_to_valuation : sc.G ≤ sc.G ^ 3 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
    have h_cubic_le_prod : 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have bounded_rational_projection_from_linear_map : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  set A : ℝ := R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ with hA
  have hs1 : 0 ≤ Real.sqrt (ceiling_step_count β r + 1) := Real.sqrt_nonneg _
  have h_ceil_nonneg : (0 : ℝ) ≤ ceiling_step_count β r + 1 := by positivity
  have h_linear_bound_5 : C₂ * total_step_count β r * A * (ceiling_step_count β r + 1) ≤ S₁ := by
    have hS1 := h_matrix_eq.h_height_lower_bound_2
    rcases le_or_gt 0 A with h_poly_coeff_nonneg | h_poly_coeff_nonneg
    · have valuation_compat_3 : 0 ≤ C := by linarith [le_max_right C₁ 0]
      have h2 : 0 ≤ total_step_count β r * A * (ceiling_step_count β r + 1) := by
        have : (0 : ℝ) ≤ total_step_count  β r := by linarith
        exact mul_nonneg (mul_nonneg this h_poly_coeff_nonneg) h_ceil_nonneg
      have := mul_le_mul_of_nonneg_right h_c2_le_c h2
      linarith
    · have h_rho_pos : (0 : ℝ) < total_step_count β r := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_neg_of_pos_of_neg (mul_pos hC₂       h_rho_pos) h_poly_coeff_nonneg).le h_ceil_nonneg
      linarith
  have h_size_bound_5 : C₂ * A * (ceiling_step_count β r + 1) ≤ (R₀ : ℝ) / (t : ℝ) := by
    rw [log_bound_32, le_div_iff₀ ht]
    have hB : 0 ≤ C * Real.sqrt (ceiling_step_count β r + 1) * (o + 1) := by
      have : 0 ≤ C := by linarith
      positivity
    rcases le_or_gt 0 A with h_poly_coeff_nonneg | h_poly_coeff_nonneg
    · have h2 : 0 ≤ A * (ceiling_step_count β r + 1) := mul_nonneg h_poly_coeff_nonneg h_ceil_nonneg
      have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_c2_le_c h2) ht.le
      have degree_formula_local_embedding_approximation := mul_nonneg ht.le hB
      linarith
    · have k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_neg_of_pos_of_neg hC₂ h_poly_coeff_nonneg).le h_ceil_nonneg) ht.le
      have : 0 ≤ (R₀ : ℝ) := Nat.cast_nonneg _
      linarith
  have opaque_X_property_from_group_data := fun i => hL (q' := q') hN s.rat ho h_matrix_eq hz coordinate_satisfies_H h_linear_bound_5 hD h_size_bound_5 i
  have hc1 : corner_distance_structure (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) (combine_box_elements h q' R₀' (lift_scaled_box (β := β) s.y))
      (4 * (C₂ * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val))) + 4 / t) :=
    approximation_bound_monotone_predicate_height_bounds coefficient_vector_injective existence_special_eigenvector (by norm_num) h_t_pos bound_applied _ opaque_X_property_from_group_data
  have norm_inv_two_complex_le_one : corner_distance_structure (combine_box_elements h q' R₀' (lift_scaled_box (β := β) s.y))
      (combine_box_elements h q' R₀' (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (ε * Real.sqrt (Fintype.card (integral_section_main Φ β r)) + 2 / t) :=
    corner_distance_structure.to_multilinear_map coefficient_vector_injective existence_special_eigenvector (by norm_num) h_t_pos R₀' h_witness_5
  have param_constraints : main_hypothesis_bundle_main_sieve_estimate c₁ Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 :=
    { parameter_constraints_main with
      env := canonical_submodule_pair.filter_condition_structure.mono (le_max_left c₁ 2000) parameter_constraints_main.env
      delta_nonneg_2 := le_rfl
      delta_nonneg_3 := le_rfl
      offset_nonneg := le_rfl
      error_nonnegativity := le_rfl
      lam_nonneg := le_rfl }
  have h_t_pow_le_q : sc.T ^ C₁ ≤ (q' : ℝ) := le_trans (Real.rpow_le_rpow_of_exponent_le analytic_approx h_c1_le_c) h_witness_7
  have hUS : Real.log q ≤ US := by
    have h1 := parameter_constraints_main.U_at_least_100
    have h2 := parameter_constraints_main.u_upper_bound
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    have h4 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
    linarith only [hz, h1, h2, h3, h4]
  have hc3 := hI (Q := q) (Q' := q') (R₀ := R₀') hN param_constraints s.h_weight_ineq s.weight_bound s.support_outside_range s.weight_eq_log_growth hq h_t_pow_le_q
    h_w_le_u hUS frobenius_power_eq h_rpow_exponent_le hR1 valuation_compat J J'
  intro X hX
  have d1 := hc1 X hX
  have d2 := norm_inv_two_complex_le_one X hX
  have d3 := hc3 X hX
  clear hc1 norm_inv_two_complex_le_one hc3 opaque_X_property_from_group_data h_witness_5 hw hε hI hL param_constraints
  have valuation_compat_3 : 0 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
  have w_pos_seven : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have h_log_sum_bound_2 : 0 ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := Real.sqrt_nonneg _
  have h_theta_bound_12 : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.h_eta_pos_4.le (Real.sqrt_nonneg _)
  have hinv : 0 < 1 / (scaled_height h * total_step_count β r) := one_div_pos.mpr ht
  have dt := dist_triangle4 ((combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)).Y X)
    ((combine_box_elements h q' R₀' (lift_scaled_box (β := β) s.y)).Y X)
    ((combine_box_elements h q' R₀' (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))).Y X)
    ((approximation_data_field_sieve_construction.iInf_mem_x fun x => (J' x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X)
  rw [log_bound_32] at d1 d2
  have ceiling_quotient_formula : 4 * (C₂ * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val))) ≤ C * (Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val)) := by
    have hX : 0 ≤ Real.sqrt (ceiling_step_count β r + 1) * (o + radius_val) := by positivity
    have h4 : 4 * C₂ ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h4 hX
    linarith only [this]
  have degree_formula_local_embedding_approximation : C₁ * (1 / (scaled_height h * total_step_count β r)) + 6 * (1 / (scaled_height h * total_step_count β r)) ≤ C * (1 / (scaled_height h * total_step_count β r)) := by
    have reduction_coordinate_height_dichotomy : C₁ + 6 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy hinv.le
    linarith only [this]
  have four_arg_typed_product : 4 / (scaled_height h * total_step_count β r) = 4 * (1 / (scaled_height h * total_step_count β r)) := by ring
  have pm_identity : 2 / (scaled_height h * total_step_count β r) = 2 * (1 / (scaled_height h * total_step_count β r)) := by ring
  have k_sq_plus_k_hilbert_nullstellensatz_core : C₁ / (scaled_height h * total_step_count β r) = C₁ * (1 / (scaled_height h * total_step_count β r)) := by ring
  have unit_shift_lemma : ε * Real.sqrt (Fintype.card (integral_section_main Φ β r)) ≤ C * ε * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [mul_assoc]
    have h_one_le_c_2 : 1 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h_one_le_c_2 h_thickening_subset
    linarith only [this]
  have pair_four_eq_neg_2 : C₁ * zmod_equidistribution_main.sieve_decay_power sc 7 ≤ C * zmod_equidistribution_main.sieve_decay_power sc 7 := mul_le_mul_of_nonneg_right h_c1_le_c w_pos_seven
  have pair_five_eq_inv : C₁ * η * Real.sqrt (r * Θ) ≤ C * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right h_c1_le_c h_theta_bound_12
  have bounded_isotropic_set_cardinality : 0 ≤ (C * Real.sqrt (ceiling_step_count β r + 1) * o + C * radius_val) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    positivity
  have ackermann_7_realization : (C₁ * zmod_equidistribution_main.sieve_decay_power sc 7 + C₁ * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) ≤
      (C * zmod_equidistribution_main.sieve_decay_power sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) :=
    mul_le_mul_of_nonneg_right (by linarith only [pair_four_eq_neg_2, pair_five_eq_inv]) h_log_sum_bound_2
  calc dist _ _ ≤ _ := dt
    _ ≤ _ := add_le_add (add_le_add d1 d2) d3
    _ ≤ _ := by linarith only [ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, bounded_isotropic_set_cardinality, ackermann_7_realization, four_arg_typed_product, pm_identity, k_sq_plus_k_hilbert_nullstellensatz_core, w_pos_seven, hinv, valuation_compat_3, h_log_sum_bound_2, h_thickening_subset, h_theta_bound_12, h_c1_le_c]

end spectral_character_approximation.main_sieve_estimate
