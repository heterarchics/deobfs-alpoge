import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block seminorm_structure)

private theorem loc_of_composed_function {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (probabilistic_independence_bounds.Loc.iInf_mem_x one_point_weighted_sum_probabilistic_independence_bounds).comp f

private theorem evaluation_pointwise_unfold {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : seminorm_structure dep → integer_valued_function) (α : seminorm_structure dep) (ω : saturation_set) :
    G.apply_group_element_at_index dep z E α ω = G.apply_group_element_at_index dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

private theorem eq_integer_lift {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : seminorm_structure dep → integer_valued_function) :
    G.apply_group_element_at_index dep z E = fun α ω => G.apply_group_element_at_index dep z (fun α' => E α' ω) α :=
  funext fun α => funext fun ω => evaluation_pointwise_unfold z E α ω

private theorem operator_commutes_with_evaluation {ι : Type} {dep : ι → ℕ} (g : exists_renaming_subgroup) (z : ι → ℤ) (E : seminorm_structure dep → integer_valued_function) :
    transformed_process g (G.apply_group_element_at_index dep z E) = G.apply_group_element_at_index dep z (transformed_process g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

theorem filtration_weight_approximation_implication : implication_m_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance _ h_degree_bound_18 h_param_14 h_ideal A d n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_covariance_2, -, -, -, -, h_extra_63, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_axioms_conj, h_theta_transform_4,
    -, -, -, -, -⟩ := trivial_opaque_structure_instance.var
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨weight_support_set, term_japaoe, h_theta_5⟩, h_intro_var_12, -⟩ := h_ideal K dep τ hN hS R q m hG
  have sl_condition := h_degree_bound_18 K dep τ hN hS
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have hπ := hN.normalized_squared_norm.1
  have h_last_5 : good_element_structure_valuation_integral_closure_convergence (fun β : partition_block dep => (Sum.inr (β, false) : separating_model_data K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_size_param : ∀ β : partition_block dep, |((y (G.partition_block.b_matrix_equality_from_gamma β) : ℤ) : ℝ)| * Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep (.inr (β, true)) + K.growth_rate_param) ≤
      Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep (.inr (β, false))) := by
    intro β
    simp only [weight_function_sieve_bilinear_intersection_axioms]
    calc |((y (G.partition_block.b_matrix_equality_from_gamma β) : ℤ) : ℝ)| * Real.exp (K.growth_rate_param + K.growth_rate_param)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.growth_rate_param + K.growth_rate_param) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.growth_rate_param) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.bound_value := Real.exp_le_exp.2 hN.span_inclusion.2.2.2.1
  obtain ⟨inverse_and_lift_in_subring, h_lift_exists_2⟩ := h_param_14 K hN (fun β : partition_block dep => (Sum.inr (β, false) : separating_model_data K dep))
    (fun β => .inr (β, true)) (fun β => y (G.partition_block.b_matrix_equality_from_gamma β)) R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) h_last_5 hS.card R.indexed_family_indep h_size_param
  have twisted_steps_complement : bounded_prime_predicate (transformed_process inverse_and_lift_in_subring (R.Z ∘ Sum.inl)) (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) (ω : saturation_set) => primrec_fst_of_tuple (lift_z_with_sum_inr K dep y) R.Z (.inl x) ω)
      (K.π / 4) := h_covariance_2 _ _ _ h_lift_exists_2 fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) v => v (.inl x)
  have h_canonical_choice_eq : (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) (ω : saturation_set) => primrec_fst_of_tuple (lift_z_with_sum_inr K dep y) R.Z (.inl x) ω) = R.Z ∘ Sum.inl := by
    funext x ω
    exact sl_condition.dep_compat_3 y _ x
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
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := by ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := mul_le_mul_of_nonneg_right h_log_norm_bound hB
      _ = (4 * K.scaled_lambda 11 + 3 * K.scaled_lambda 73) * K.J := by
          linear_combination 4 * h_block_one + 3 * h_power_shift_2
      _ ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) left_kernel_of_one_minus_eps.le
  ·
    have A_succ2_E1 : bounded_prime_predicate (transformed_process weight_support_set R.F)
        (fun α ω => polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (lift_to_extended_index K dep τ α)) (K.π / 4) :=
      h_covariance_2 _ _ _ term_japaoe fun α v => v (lift_to_extended_index K dep τ α)
    have h_loc_transformed : ∀ α, Loc (transformed_process weight_support_set R.F α) := fun α => (one_point_weighted_sum_probabilistic_independence_bounds _).loc_action weight_support_set
    have h_poly_eval_loc : ∀ α, Loc ((fun α ω => polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω)
        (lift_to_extended_index K dep τ α) : seminorm_structure dep → integer_valued_function) α) :=
      fun α => loc_of_composed_function R.Z one_point_weighted_sum_probabilistic_independence_bounds fun v => polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m) v (lift_to_extended_index K dep τ α)
    have E2 := h_extra_63 _ _ _ inverse_and_lift_in_subring h_loc_transformed h_poly_eval_loc A_succ2_E1
    have weight_decomposition_proximity : bounded_prime_predicate (transformed_process inverse_and_lift_in_subring (fun α ω => polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (lift_to_extended_index K dep τ α)))
        (fun α ω => polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m) (lift_z_with_sum_inr K dep y fun α' => R.Z α' ω) (lift_to_extended_index K dep τ α))
        (K.π / 4) :=
      h_covariance_2 _ _ _ h_lift_exists_2 fun α v => polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m) v (lift_to_extended_index K dep τ α)
    have valuation_integrality_spectral : (fun α (ω : saturation_set) => polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m) (lift_z_with_sum_inr K dep y fun α' => R.Z α' ω)
          (lift_to_extended_index K dep τ α)) =
        G.apply_group_element_at_index dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
          (fun α ω => polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (lift_to_extended_index K dep τ α)) := by
      funext α ω
      rw [evaluation_pointwise_unfold]
      have h := congrFun (sl_condition.dep_compat_2 (((q : ℕ) : ℤ) ^ m) y fun α' => R.Z α' ω) α
      simp only [Function.comp_apply] at h
      simp only [pow_mul]
      exact h
    rw [valuation_integrality_spectral] at weight_decomposition_proximity
    have E6 := h_covariance_2 _ _ _ (h_axioms_conj _ _ _ A_succ2_E1) fun α v => G.apply_group_element_at_index dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v α
    rw [← eq_integer_lift, ← eq_integer_lift] at E6
    have T := h_theta_transform_4 _ _ _ _ _ (h_theta_transform_4 _ _ _ _ _ E2 weight_decomposition_proximity) E6
    have h_loc_transformed_2 : ∀ α, Loc (transformed_process inverse_and_lift_in_subring (transformed_process weight_support_set R.F) α) := fun α => ((one_point_weighted_sum_probabilistic_independence_bounds _).loc_action weight_support_set).loc_action inverse_and_lift_in_subring
    have h_loc_all : ∀ α, Loc (G.apply_group_element_at_index dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) (transformed_process weight_support_set R.F) α) := by
      intro α
      rw [eq_integer_lift]
      exact loc_of_composed_function (transformed_process weight_support_set R.F) h_loc_transformed fun v => G.apply_group_element_at_index dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v α
    have E7 := h_extra_63 _ _ _ weight_support_set⁻¹ h_loc_transformed_2 h_loc_all T
    have hInv : transformed_process weight_support_set⁻¹ (transformed_process weight_support_set R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : transformed_process (weight_support_set⁻¹ * inverse_and_lift_in_subring * weight_support_set) R.F = transformed_process weight_support_set⁻¹ (transformed_process inverse_and_lift_in_subring (transformed_process weight_support_set R.F)) := by
      rw [hComp, hComp]
    rw [operator_commutes_with_evaluation, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end bounded_height_framework.E.sieve_parameter_context
