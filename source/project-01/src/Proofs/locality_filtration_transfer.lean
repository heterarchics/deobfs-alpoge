import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function realizes_L exists_nonvanishing_homogeneous transformed_process)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple separates_points_by_algebra_maps)
open bounded_height_framework_2.G (partition_block dimension_parameters)

private theorem loc_of_composed_function {σ : Type} [Finite σ] (Z : σ → integer_valued_function) (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp f

private theorem commutation_of_map_and_transform {σ τ : Type} (g : exists_renaming_subgroup) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_valued_function) :
    transformed_process g (primrec_fst_of_tuple φ Z) = primrec_fst_of_tuple φ (transformed_process g Z) :=
  rfl

theorem filtration_weight_approximation_implication : implication_m_sieve_bilinear_intersection_axioms := by
  intro h_intro_var_63 h_degree_bound_22 mid_bound h_ideal_2 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_covariance, -, -, -, -, h_extra_83, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_axioms_conj,
    h_theta_transform_5, -, -, -, -, -⟩ := bounded_height_framework_2.E.all_axioms_conjunction_holds
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨block_assembly_clm, term_axeadg, h_theta_6⟩, h_intro_var_20, -⟩ := h_ideal_2 K dep τ hN hS R q m hG
  have hr_applied := h_intro_var_63 K dep τ hN hS
  have sl_condition := h_degree_bound_22 K dep τ hN hS
  have morphism_evaluation_at_points : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have hπ := hN.normalized_squared_norm.1
  have h_last_5 : separates_points_by_algebra_maps (fun β : partition_block dep => (Sum.inr (β, false) : extended_index_type_sieve_bilinear_intersection_axioms K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_size_param : ∀ (β : partition_block dep) (I : K.C), |((y (G.partition_block.fst_2 β) I : ℤ) : ℝ)| *
      Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep (.inr (β, true)) + 2 * K.x * K.r + K.growth_rate_param) ≤
        Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep (.inr (β, false))) := by
    intro β I
    simp only [weight_function_sieve_bilinear_intersection_axioms]
    calc |((y (G.partition_block.fst_2 β) I : ℤ) : ℝ)| * Real.exp (K.growth_rate_param + 2 * K.x * K.r + K.growth_rate_param)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.growth_rate_param + 2 * K.x * K.r + K.growth_rate_param) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.growth_rate_param + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.bound_value := Real.exp_le_exp.2 (by linarith [hN.root_in_subfield.1, hN.root_in_subfield.2.2.2.1])
  obtain ⟨inverse_and_lift_in_subring, h_lift_exists_2⟩ := ((mid_bound K hN).2 R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) R.indexed_family_indep hr_applied.card.1).2.2
    (fun β : partition_block dep => (Sum.inr (β, false) : extended_index_type_sieve_bilinear_intersection_axioms K dep)) (fun β => .inr (β, true))
    (fun β => y (G.partition_block.fst_2 β)) h_last_5 h_size_param
  have hW : exists_nonvanishing_homogeneous (transformed_process inverse_and_lift_in_subring R.Z) (primrec_fst_of_tuple (lift_z_with_sum_inr K dep y) R.Z) (K.π / 4) := h_lift_exists_2
  have twisted_steps_complement : exists_nonvanishing_homogeneous (transformed_process inverse_and_lift_in_subring (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) (ω : product_finite_type) => primrec_fst_of_tuple (lift_z_with_sum_inr K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_covariance _ _ _ hW fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) v => v (.inl x.1, x.2)
  have h_canonical_choice_eq_3 : (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) (ω : product_finite_type) => primrec_fst_of_tuple (lift_z_with_sum_inr K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact sl_condition.dep_compat_3 y _ x.1 x.2
  rw [h_canonical_choice_eq_3] at twisted_steps_complement
  have zero_le_w_mul_d : dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) ≤ m * (3 * K.scaled_lambda 60) :=
    h_intro_var_20 inverse_and_lift_in_subring (le_trans twisted_steps_complement (by linarith))
  refine ⟨block_assembly_clm⁻¹ * inverse_and_lift_in_subring * block_assembly_clm, ?_, ?_⟩
  ·
    have hdist : dist ((block_assembly_clm⁻¹ * inverse_and_lift_in_subring * block_assembly_clm) • R.scaled_y0 q m) (R.scaled_y0 q m) ≤
        2 * dist (block_assembly_clm • R.scaled_y0 q m) (R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) := by
      calc dist ((block_assembly_clm⁻¹ * inverse_and_lift_in_subring * block_assembly_clm) • R.scaled_y0 q m) (R.scaled_y0 q m)
          = dist (inverse_and_lift_in_subring • block_assembly_clm • R.scaled_y0 q m) (block_assembly_clm • R.scaled_y0 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul block_assembly_clm, smul_inv_smul]
        _ ≤ dist (inverse_and_lift_in_subring • block_assembly_clm • R.scaled_y0 q m) (inverse_and_lift_in_subring • R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) +
            dist (R.scaled_y0 q m) (block_assembly_clm • R.scaled_y0 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (block_assembly_clm • R.scaled_y0 q m) (R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) := by
            rw [_root_.dist_smul, dist_comm (R.scaled_y0 q m)]; ring
    have nonvanishing_log_representation : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_log_norm_bound_2 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.root_in_subfield.1])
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
    calc Real.log ((q : ℕ) : ℝ) * dist ((block_assembly_clm⁻¹ * inverse_and_lift_in_subring * block_assembly_clm) • R.scaled_y0 q m) (R.scaled_y0 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.scaled_lambda 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) nonvanishing_log_representation
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := mul_le_mul_of_nonneg_right h_log_norm_bound_2 hB
      _ = (4 * K.scaled_lambda 11 + 3 * K.scaled_lambda 73) * K.J := by
          linear_combination 4 * h_block_one + 3 * h_power_shift_2
      _ ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) left_kernel_of_one_minus_eps.le
  ·
    have weighted_finsupp_sum_def : exists_nonvanishing_homogeneous (transformed_process block_assembly_clm R.F) (fun (x : dimension_parameters dep × K.C) (ω : product_finite_type) =>
        reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2))
        (K.π / 4) :=
      h_covariance _ _ _ term_axeadg fun (x : dimension_parameters dep × K.C) v => v (lift_to_extended_index K dep τ x.1, x.2)
    have h_loc_transformed : ∀ x, Loc (transformed_process block_assembly_clm R.F x) := fun x => (morphism_evaluation_at_points _).loc_rename block_assembly_clm
    have h_poly_eval_loc : ∀ x : dimension_parameters dep × K.C, Loc (fun ω : product_finite_type =>
        reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2)) :=
      fun x => loc_of_composed_function R.Z morphism_evaluation_at_points fun v =>
        reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) v (lift_to_extended_index K dep τ x.1, x.2)
    have E2 := h_extra_83 _ _ _ inverse_and_lift_in_subring h_loc_transformed h_poly_eval_loc weighted_finsupp_sum_def
    have weight_decomposition_proximity : exists_nonvanishing_homogeneous (transformed_process inverse_and_lift_in_subring (fun (x : dimension_parameters dep × K.C) (ω : product_finite_type) =>
          reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2)))
        (fun (x : dimension_parameters dep × K.C) (ω : product_finite_type) =>
          reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (lift_z_with_sum_inr K dep y fun α => R.Z α ω)
            (lift_to_extended_index K dep τ x.1, x.2)) (K.π / 4) :=
      h_covariance _ _ _ hW fun (x : dimension_parameters dep × K.C) v =>
        reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) v (lift_to_extended_index K dep τ x.1, x.2)
    have valuation_integrality_spectral : (fun (x : dimension_parameters dep × K.C) (ω : product_finite_type) =>
          reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (lift_z_with_sum_inr K dep y fun α => R.Z α ω)
            (lift_to_extended_index K dep τ x.1, x.2)) =
        primrec_fst_of_tuple (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
          (fun (x : dimension_parameters dep × K.C) (ω : product_finite_type) =>
            reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (sl_condition.dep_compat_2 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [valuation_integrality_spectral] at weight_decomposition_proximity
    have E6 := h_covariance _ _ _ (h_axioms_conj _ _ _ weighted_finsupp_sum_def) fun (x : dimension_parameters dep × K.C) v =>
      lift_z_with_pair K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v x
    have T : exists_nonvanishing_homogeneous (transformed_process inverse_and_lift_in_subring (transformed_process block_assembly_clm R.F))
        (primrec_fst_of_tuple (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) (transformed_process block_assembly_clm R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_theta_transform_5 _ _ _ _ _ (h_theta_transform_5 _ _ _ _ _ E2 weight_decomposition_proximity) E6
    have h_loc_transformed_2 : ∀ x, Loc (transformed_process inverse_and_lift_in_subring (transformed_process block_assembly_clm R.F) x) := fun x => ((morphism_evaluation_at_points _).loc_rename block_assembly_clm).loc_rename inverse_and_lift_in_subring
    have h_loc_all : ∀ x, Loc (primrec_fst_of_tuple (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
        (transformed_process block_assembly_clm R.F) x) := fun x =>
      loc_of_composed_function (transformed_process block_assembly_clm R.F) h_loc_transformed fun v =>
        lift_z_with_pair K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v x
    have E7 := h_extra_83 _ _ _ block_assembly_clm⁻¹ h_loc_transformed_2 h_loc_all T
    have hInv : transformed_process block_assembly_clm⁻¹ (transformed_process block_assembly_clm R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : transformed_process (block_assembly_clm⁻¹ * inverse_and_lift_in_subring * block_assembly_clm) R.F = transformed_process block_assembly_clm⁻¹ (transformed_process inverse_and_lift_in_subring (transformed_process block_assembly_clm R.F)) := by
      rw [hComp, hComp]
    rw [commutation_of_map_and_transform, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
