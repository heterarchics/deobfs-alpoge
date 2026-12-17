import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

private theorem loc_of_composed_function {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp f

private theorem evaluation_pointwise_unfold {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : dimension_parameters dep → integer_valued_function) (α : dimension_parameters dep) (ω : product_finite_type) :
    G.derivation_wronskian_property_transfer dep z E α ω = G.derivation_wronskian_property_transfer dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

private theorem eq_integer_lift {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : dimension_parameters dep → integer_valued_function) :
    G.derivation_wronskian_property_transfer dep z E = fun α ω => G.derivation_wronskian_property_transfer dep z (fun α' => E α' ω) α :=
  funext fun α => funext fun ω => evaluation_pointwise_unfold z E α ω

private theorem operator_commutes_with_evaluation {ι : Type} {dep : ι → ℕ} (g : exists_renaming_subgroup) (z : ι → ℤ) (E : dimension_parameters dep → integer_valued_function) :
    transformed_process g (G.derivation_wronskian_property_transfer dep z E) = G.derivation_wronskian_property_transfer dep z (transformed_process g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

theorem opaque_filtration_weight_approximation_implication : implication_m_prop := by
  intro trivial_opaque_structure_instance _ h_degree_bound_17 h_param_10 h_ideal_2 A d n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_covariance, -, -, -, -, h_extra_70, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_axioms_conj, h_theta_transform_2,
    -, -, -, -, -⟩ := trivial_opaque_structure_instance.var
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨defect_function, term_javpxa, h_theta_3⟩, h_intro_var_14, -⟩ := h_ideal_2 K dep τ hN hS R q m hG
  have sl_condition := h_degree_bound_17 K dep τ hN hS
  have morphism_evaluation_at_points : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have hπ := hN.normalized_squared_norm.1
  have h_last_5 : separates_points_by_algebra_maps (fun β : partition_block dep => (Sum.inr (β, false) : connected_decomposition_group_action K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_size_param : ∀ β : partition_block dep, |((y (G.partition_block.fst_2 β) : ℤ) : ℝ)| * Real.exp (S_bound K dep (.inr (β, true)) + K.growth_rate_param) ≤
      Real.exp (S_bound K dep (.inr (β, false))) := by
    intro β
    simp only [S_bound]
    calc |((y (G.partition_block.fst_2 β) : ℤ) : ℝ)| * Real.exp (K.growth_rate_param + K.growth_rate_param)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.growth_rate_param + K.growth_rate_param) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.growth_rate_param) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.bound_value := Real.exp_le_exp.2 hN.root_in_subfield.2.2.2.1
  obtain ⟨inverse_and_lift_in_subring, h_lift_exists_3⟩ := h_param_10 K hN (fun β : partition_block dep => (Sum.inr (β, false) : connected_decomposition_group_action K dep))
    (fun β => .inr (β, true)) (fun β => y (G.partition_block.fst_2 β)) R.Z (S_bound K dep) h_last_5 hS.card R.indexed_family_indep h_size_param
  have twisted_steps_complement : exists_nonvanishing_homogeneous (transformed_process inverse_and_lift_in_subring (R.Z ∘ Sum.inl)) (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) (ω : product_finite_type) => ack_le_add_iter (weighted_sum_operator_y K dep y) R.Z (.inl x) ω)
      (K.π / 4) := h_covariance _ _ _ h_lift_exists_3 fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) v => v (.inl x)
  have h_canonical_choice_eq_3 : (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) (ω : product_finite_type) => ack_le_add_iter (weighted_sum_operator_y K dep y) R.Z (.inl x) ω) = R.Z ∘ Sum.inl := by
    funext x ω
    exact sl_condition.dep_compat_3 y _ x
  rw [h_canonical_choice_eq_3] at twisted_steps_complement
  have zero_le_w_mul_d : dist (inverse_and_lift_in_subring • R.frame_point_map q m) (R.frame_point_map q m) ≤ m * (3 * K.scaled_lambda 60) :=
    h_intro_var_14 inverse_and_lift_in_subring (le_trans twisted_steps_complement (by linarith))
  refine ⟨defect_function⁻¹ * inverse_and_lift_in_subring * defect_function, ?_, ?_⟩
  ·
    have hdist : dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • R.frame_point_map q m) (R.frame_point_map q m) ≤
        2 * dist (defect_function • R.frame_point_map q m) (R.frame_point_map q m) + dist (inverse_and_lift_in_subring • R.frame_point_map q m) (R.frame_point_map q m) := by
      calc dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • R.frame_point_map q m) (R.frame_point_map q m)
          = dist (inverse_and_lift_in_subring • defect_function • R.frame_point_map q m) (defect_function • R.frame_point_map q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul defect_function, smul_inv_smul]
        _ ≤ dist (inverse_and_lift_in_subring • defect_function • R.frame_point_map q m) (inverse_and_lift_in_subring • R.frame_point_map q m) + dist (inverse_and_lift_in_subring • R.frame_point_map q m) (R.frame_point_map q m) +
            dist (R.frame_point_map q m) (defect_function • R.frame_point_map q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (defect_function • R.frame_point_map q m) (R.frame_point_map q m) + dist (inverse_and_lift_in_subring • R.frame_point_map q m) (R.frame_point_map q m) := by
            rw [_root_.dist_smul, dist_comm (R.frame_point_map q m)]; ring
    have nonvanishing_log_representation : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_log_norm_bound : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.root_in_subfield.1])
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
    have h_n_pos_2 := hN.w_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.Q_pos.le 2) hN.sieve_lambda_positive.le))
        (mul_nonneg (by norm_num) (hN.w_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • R.frame_point_map q m) (R.frame_point_map q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.scaled_lambda 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) nonvanishing_log_representation
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := by ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := mul_le_mul_of_nonneg_right h_log_norm_bound hB
      _ = (4 * K.scaled_lambda 11 + 3 * K.scaled_lambda 73) * K.J := by
          linear_combination 4 * h_block_one + 3 * h_power_shift_2
      _ ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) left_kernel_of_one_minus_eps.le
  ·
    have eval_fst_ring_hom : exists_nonvanishing_homogeneous (transformed_process defect_function R.F)
        (fun α ω => recursive_polynomial_evaluation_main_implication_chain_2 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (pair_def K dep τ α)) (K.π / 4) :=
      h_covariance _ _ _ term_javpxa fun α v => v (pair_def K dep τ α)
    have h_loc_transformed : ∀ α, Loc (transformed_process defect_function R.F α) := fun α => (morphism_evaluation_at_points _).loc_rename defect_function
    have h_poly_eval_loc : ∀ α, Loc ((fun α ω => recursive_polynomial_evaluation_main_implication_chain_2 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω)
        (pair_def K dep τ α) : dimension_parameters dep → integer_valued_function) α) :=
      fun α => loc_of_composed_function R.Z morphism_evaluation_at_points fun v => recursive_polynomial_evaluation_main_implication_chain_2 K dep τ (((q : ℕ) : ℤ) ^ m) v (pair_def K dep τ α)
    have E2 := h_extra_70 _ _ _ inverse_and_lift_in_subring h_loc_transformed h_poly_eval_loc eval_fst_ring_hom
    have weight_decomposition_proximity : exists_nonvanishing_homogeneous (transformed_process inverse_and_lift_in_subring (fun α ω => recursive_polynomial_evaluation_main_implication_chain_2 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (pair_def K dep τ α)))
        (fun α ω => recursive_polynomial_evaluation_main_implication_chain_2 K dep τ (((q : ℕ) : ℤ) ^ m) (weighted_sum_operator_y K dep y fun α' => R.Z α' ω) (pair_def K dep τ α))
        (K.π / 4) :=
      h_covariance _ _ _ h_lift_exists_3 fun α v => recursive_polynomial_evaluation_main_implication_chain_2 K dep τ (((q : ℕ) : ℤ) ^ m) v (pair_def K dep τ α)
    have valuation_integrality_spectral : (fun α (ω : product_finite_type) => recursive_polynomial_evaluation_main_implication_chain_2 K dep τ (((q : ℕ) : ℤ) ^ m) (weighted_sum_operator_y K dep y fun α' => R.Z α' ω)
          (pair_def K dep τ α)) =
        G.derivation_wronskian_property_transfer dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
          (fun α ω => recursive_polynomial_evaluation_main_implication_chain_2 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (pair_def K dep τ α)) := by
      funext α ω
      rw [evaluation_pointwise_unfold]
      have h := congrFun (sl_condition.dep_compat_2 (((q : ℕ) : ℤ) ^ m) y fun α' => R.Z α' ω) α
      simp only [Function.comp_apply] at h
      simp only [pow_mul]
      exact h
    rw [valuation_integrality_spectral] at weight_decomposition_proximity
    have E6 := h_covariance _ _ _ (h_axioms_conj _ _ _ eval_fst_ring_hom) fun α v => G.derivation_wronskian_property_transfer dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v α
    rw [← eq_integer_lift, ← eq_integer_lift] at E6
    have T := h_theta_transform_2 _ _ _ _ _ (h_theta_transform_2 _ _ _ _ _ E2 weight_decomposition_proximity) E6
    have h_loc_transformed_2 : ∀ α, Loc (transformed_process inverse_and_lift_in_subring (transformed_process defect_function R.F) α) := fun α => ((morphism_evaluation_at_points _).loc_rename defect_function).loc_rename inverse_and_lift_in_subring
    have h_loc_all : ∀ α, Loc (G.derivation_wronskian_property_transfer dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) (transformed_process defect_function R.F) α) := by
      intro α
      rw [eq_integer_lift]
      exact loc_of_composed_function (transformed_process defect_function R.F) h_loc_transformed fun v => G.derivation_wronskian_property_transfer dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v α
    have E7 := h_extra_70 _ _ _ defect_function⁻¹ h_loc_transformed_2 h_loc_all T
    have hInv : transformed_process defect_function⁻¹ (transformed_process defect_function R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : transformed_process (defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) R.F = transformed_process defect_function⁻¹ (transformed_process inverse_and_lift_in_subring (transformed_process defect_function R.F)) := by
      rw [hComp, hComp]
    rw [operator_commutes_with_evaluation, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
