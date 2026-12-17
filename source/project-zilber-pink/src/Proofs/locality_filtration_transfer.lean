import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple good_element_structure_valuation_integral_closure_convergence)
open bounded_height_framework.G (partition_block seminorm_structure)

private theorem loc_of_composed_function {σ : Type} [Finite σ] (Z : σ → integer_valued_function) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (probabilistic_independence_bounds.Loc.iInf_mem_x one_point_weighted_sum_probabilistic_independence_bounds).comp f

private theorem commutation_of_map_and_transform {σ τ : Type} (g : exists_renaming_subgroup) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_valued_function) :
    transformed_process g (primrec_fst_of_tuple φ Z) = primrec_fst_of_tuple φ (transformed_process g Z) :=
  rfl

theorem filtration_weight_approximation_implication : implication_m_sieve_bilinear_intersection_axioms := by
  intro h_intro_var_57 h_degree_bound_18 mid_bound h_ideal A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_covariance_2, -, -, -, -, h_extra_63, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_axioms_conj,
    h_theta_transform_4, -, -, -, -, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨weight_support_set, term_japaoe, h_theta_5⟩, h_intro_var_12, -⟩ := h_ideal K dep τ hN hS R q m hG
  have hr_applied := h_intro_var_57 K dep τ hN hS
  have sl_condition := h_degree_bound_18 K dep τ hN hS
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have hπ := hN.normalized_squared_norm.1
  have h_last_5 : good_element_structure_valuation_integral_closure_convergence (fun β : partition_block dep => (Sum.inr (β, false) : separating_model_data K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_size_param : ∀ (β : partition_block dep) (I : K.C), |((y (G.partition_block.b_matrix_equality_from_gamma β) I : ℤ) : ℝ)| *
      Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep (.inr (β, true)) + 2 * K.x * K.r + K.growth_rate_param) ≤
        Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep (.inr (β, false))) := by
    intro β I
    simp only [weight_function_sieve_bilinear_intersection_axioms]
    calc |((y (G.partition_block.b_matrix_equality_from_gamma β) I : ℤ) : ℝ)| * Real.exp (K.growth_rate_param + 2 * K.x * K.r + K.growth_rate_param)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.growth_rate_param + 2 * K.x * K.r + K.growth_rate_param) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.growth_rate_param + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.bound_value := Real.exp_le_exp.2 (by linarith [hN.span_inclusion.1, hN.span_inclusion.2.2.2.1])
  obtain ⟨inverse_and_lift_in_subring, h_lift_exists_2⟩ := ((mid_bound K hN).2 R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) R.indexed_family_indep hr_applied.card.1).2.2
    (fun β : partition_block dep => (Sum.inr (β, false) : separating_model_data K dep)) (fun β => .inr (β, true))
    (fun β => y (G.partition_block.b_matrix_equality_from_gamma β)) h_last_5 h_size_param
  have hW : bounded_prime_predicate (transformed_process inverse_and_lift_in_subring R.Z) (primrec_fst_of_tuple (lift_z_with_sum_inr K dep y) R.Z) (K.π / 4) := h_lift_exists_2
  have twisted_steps_complement : bounded_prime_predicate (transformed_process inverse_and_lift_in_subring (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) (ω : saturation_set) => primrec_fst_of_tuple (lift_z_with_sum_inr K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_covariance_2 _ _ _ hW fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) v => v (.inl x.1, x.2)
  have h_canonical_choice_eq : (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) (ω : saturation_set) => primrec_fst_of_tuple (lift_z_with_sum_inr K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact sl_condition.dep_compat_3 y _ x.1 x.2
  rw [h_canonical_choice_eq] at twisted_steps_complement
  have zero_le_w_mul_d : dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) ≤ m * (3 * K.scaled_lambda 60) :=
    h_intro_var_12 inverse_and_lift_in_subring (le_trans twisted_steps_complement (by linarith))
  refine ⟨weight_support_set⁻¹ * inverse_and_lift_in_subring * weight_support_set, ?_, ?_⟩
  ·
    have hdist : dist ((weight_support_set⁻¹ * inverse_and_lift_in_subring * weight_support_set) • R.scaled_y0 q m) (R.scaled_y0 q m) ≤
        2 * dist (weight_support_set • R.scaled_y0 q m) (R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) := by
      calc dist ((weight_support_set⁻¹ * inverse_and_lift_in_subring * weight_support_set) • R.scaled_y0 q m) (R.scaled_y0 q m)
          = dist (inverse_and_lift_in_subring • weight_support_set • R.scaled_y0 q m) (weight_support_set • R.scaled_y0 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul weight_support_set, smul_inv_smul]
        _ ≤ dist (inverse_and_lift_in_subring • weight_support_set • R.scaled_y0 q m) (inverse_and_lift_in_subring • R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) +
            dist (R.scaled_y0 q m) (weight_support_set • R.scaled_y0 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (weight_support_set • R.scaled_y0 q m) (R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) := by
            rw [_root_.dist_smul, dist_comm (R.scaled_y0 q m)]; ring
    have nonvanishing_log_representation : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_log_norm_bound : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.span_inclusion.1])
    have left_kernel_of_one_minus_eps := hN.j_positive
    have h_block_one : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.scaled_lambda 11 * K.J := by
      have h1 : K.L * K.scaled_lambda 0 = K.scaled_lambda 13 * K.J := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13 0
      have h2 : (K.Q : ℝ) ^ 2 * K.scaled_lambda 13 = K.scaled_lambda 11 := hN.w_power_shift rfl
      rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.scaled_lambda 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have h_power_shift_2 : K.L * K.scaled_lambda 60 = K.scaled_lambda 73 * K.J := growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.L_w_shift_by_13 60
    have h_pos_le : K.scaled_lambda 73 ≤ K.scaled_lambda 11 := hN.w_antitone (by norm_num)
    have hd_one_one : 100 * K.scaled_lambda 11 ≤ K.scaled_lambda 10 := hN.w_strict_shrink (by norm_num)
    have h_n_pos_3 := hN.w_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.q_positive.le 2) hN.lam_pos_parameter_bounds_inequalities.le))
        (mul_nonneg (by norm_num) (hN.w_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((weight_support_set⁻¹ * inverse_and_lift_in_subring * weight_support_set) • R.scaled_y0 q m) (R.scaled_y0 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.scaled_lambda 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) nonvanishing_log_representation
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := mul_le_mul_of_nonneg_right h_log_norm_bound hB
      _ = (4 * K.scaled_lambda 11 + 3 * K.scaled_lambda 73) * K.J := by
          linear_combination 4 * h_block_one + 3 * h_power_shift_2
      _ ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) left_kernel_of_one_minus_eps.le
  ·
    have A_succ2_E1 : bounded_prime_predicate (transformed_process weight_support_set R.F) (fun (x : seminorm_structure dep × K.C) (ω : saturation_set) =>
        reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2))
        (K.π / 4) :=
      h_covariance_2 _ _ _ term_japaoe fun (x : seminorm_structure dep × K.C) v => v (lift_to_extended_index K dep τ x.1, x.2)
    have h_loc_transformed : ∀ x, Loc (transformed_process weight_support_set R.F x) := fun x => (one_point_weighted_sum_probabilistic_independence_bounds _).loc_action weight_support_set
    have h_poly_eval_loc : ∀ x : seminorm_structure dep × K.C, Loc (fun ω : saturation_set =>
        reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2)) :=
      fun x => loc_of_composed_function R.Z one_point_weighted_sum_probabilistic_independence_bounds fun v =>
        reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) v (lift_to_extended_index K dep τ x.1, x.2)
    have E2 := h_extra_63 _ _ _ inverse_and_lift_in_subring h_loc_transformed h_poly_eval_loc A_succ2_E1
    have weight_decomposition_proximity : bounded_prime_predicate (transformed_process inverse_and_lift_in_subring (fun (x : seminorm_structure dep × K.C) (ω : saturation_set) =>
          reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2)))
        (fun (x : seminorm_structure dep × K.C) (ω : saturation_set) =>
          reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (lift_z_with_sum_inr K dep y fun α => R.Z α ω)
            (lift_to_extended_index K dep τ x.1, x.2)) (K.π / 4) :=
      h_covariance_2 _ _ _ hW fun (x : seminorm_structure dep × K.C) v =>
        reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) v (lift_to_extended_index K dep τ x.1, x.2)
    have valuation_integrality_spectral : (fun (x : seminorm_structure dep × K.C) (ω : saturation_set) =>
          reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (lift_z_with_sum_inr K dep y fun α => R.Z α ω)
            (lift_to_extended_index K dep τ x.1, x.2)) =
        primrec_fst_of_tuple (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
          (fun (x : seminorm_structure dep × K.C) (ω : saturation_set) =>
            reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (sl_condition.dep_compat_2 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [valuation_integrality_spectral] at weight_decomposition_proximity
    have E6 := h_covariance_2 _ _ _ (h_axioms_conj _ _ _ A_succ2_E1) fun (x : seminorm_structure dep × K.C) v =>
      lift_z_with_pair K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v x
    have T : bounded_prime_predicate (transformed_process inverse_and_lift_in_subring (transformed_process weight_support_set R.F))
        (primrec_fst_of_tuple (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) (transformed_process weight_support_set R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_theta_transform_4 _ _ _ _ _ (h_theta_transform_4 _ _ _ _ _ E2 weight_decomposition_proximity) E6
    have h_loc_transformed_2 : ∀ x, Loc (transformed_process inverse_and_lift_in_subring (transformed_process weight_support_set R.F) x) := fun x => ((one_point_weighted_sum_probabilistic_independence_bounds _).loc_action weight_support_set).loc_action inverse_and_lift_in_subring
    have h_loc_all : ∀ x, Loc (primrec_fst_of_tuple (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
        (transformed_process weight_support_set R.F) x) := fun x =>
      loc_of_composed_function (transformed_process weight_support_set R.F) h_loc_transformed fun v =>
        lift_z_with_pair K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v x
    have E7 := h_extra_63 _ _ _ weight_support_set⁻¹ h_loc_transformed_2 h_loc_all T
    have hInv : transformed_process weight_support_set⁻¹ (transformed_process weight_support_set R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : transformed_process (weight_support_set⁻¹ * inverse_and_lift_in_subring * weight_support_set) R.F = transformed_process weight_support_set⁻¹ (transformed_process inverse_and_lift_in_subring (transformed_process weight_support_set R.F)) := by
      rw [hComp, hComp]
    rw [commutation_of_map_and_transform, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
