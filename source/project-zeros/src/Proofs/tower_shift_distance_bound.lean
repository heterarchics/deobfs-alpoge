module

public import Proofs.kernel_equivariance_local
public import Proofs.convex_cone_partial_sums
public import Proofs.mollifier_step_functions
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.convex_finsum_properties
public import Proofs.conditional_expectation
public import Proofs.admissible_density_projection
public import Proofs.good_regime_eventual_bounds
public import Proofs.independent_family_props
public import Proofs.normed_cone_structure
public import Proofs.step_function_integration
public import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space

variable (A : matroid_structure_entropy_decomposition_determinant_3) {Γ Θ G : Type} [Fintype Γ] [Fintype Θ] [Fintype G] [AddCommGroup G]

theorem distance_bound_with_tower_shift {B' : product_finite_type → Γ} {Z : product_finite_type → Θ} {D : product_finite_type → G}
    (hU : uniform_random_variable fun ω => (B' ω, Z ω, D ω)) (ι : Γ → G) {a a₂ : A.M.F} (ha : a.step_mean = 0)
    (bilinear_form_add_left_pointwise_product_bilinear_shift : stabilizer_of_coloring (shifted_pair B' Z) a) (ha₂ : a₂.step_mean = 0)
    (stabilizer_shifted_pair_3 : stabilizer_of_coloring (shifted_pair (fun ω => D ω + ι (B' ω)) Z) a₂) {e o : ℝ}
    (hd : dist (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ≤ e)
    (hip : inner_product_form a (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ≤ o) :
    dist (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
        (preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => D ω + ι (B' ω))) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (preserves_truncation Z (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'))
        (preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => D ω + ι (B' ω)))) ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (preserves_truncation Z (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ≤
        2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B'))) := by
  classical
  set etale_lifting : product_finite_type → G := fun ω => D ω + ι (B' ω) with etale_lifting_3
  have extension_defect : uniform_random_variable (shifted_pair (shifted_pair B' Z) D) := indep_equiv_map hU (Equiv.prodAssoc Γ Θ G).symm
  let e2 : Γ × Θ × G ≃ Γ × G × Θ :=
    { toFun := fun q => (q.1, q.2.2 + ι q.1, q.2.1)
      invFun := fun q => (q.1, q.2.2, q.2.1 - ι q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have threshold_bound_indexing_construction : uniform_random_variable (shifted_pair B' (shifted_pair etale_lifting Z)) := indep_equiv_map hU e2
  have hI1 : Indep (shifted_pair B' Z) D := (indep_pair_iff_probabilistic_independence_bounds_3.1 extension_defect).2.2
  have hI2 : Indep B' (shifted_pair etale_lifting Z) := (indep_pair_iff_probabilistic_independence_bounds_3.1 threshold_bound_indexing_construction).2.2
  have indep_b_prime_z : Indep B' Z := hI2.mono (indep_self _) (indep_right _ _)
  have h_indep_etale : Indep B' etale_lifting := hI2.mono (indep_self _) (indep_left _ _)
  have h_indep_b : Indep B' D := hI1.mono (indep_left _ _) (indep_self _)
  have h_log_le_4 : Loc B' := indep_b_prime_z.1
  have log_ratio_nonneg_2 : Loc D := h_indep_b.2.1
  have h_etale : Loc etale_lifting := h_indep_etale.2.1
  have h_proper_analytic_action : uniform_random_variable (shifted_pair B' D) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨indep_fst (indep_pair_iff_probabilistic_independence_bounds_3.1 extension_defect).1, (indep_pair_iff_probabilistic_independence_bounds_3.1 extension_defect).2.1, h_indep_b⟩
  have h_loc_5 : Loc (shifted_pair B' D) := h_proper_analytic_action.1
  have hf1 : measurable_wrt (shifted_pair B' D) (shifted_pair etale_lifting B') := by
    intro ω ω' h
    simp only [etale_lifting_3, shifted_pair, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact ⟨h2, add_right_cancel h1⟩
  have hf2 : measurable_wrt (shifted_pair etale_lifting B') (shifted_pair B' D) := by
    intro ω ω' h
    simp only [etale_lifting_3, shifted_pair, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1, h2], h1⟩
  have exponential_growth_bounds_4 : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') := loc_implies_of_construction h_log_le_4
  have polynomial_seventh_power_bound : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) := loc_implies_of_construction log_ratio_nonneg_2
  have composite_ceil : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting) := loc_implies_of_construction h_etale
  have spec_inclusion_to_invertible_subalgebra : stabilizer_of_coloring B' (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') := W_Z_satisfies_predicate h_log_le_4
  have linear_combination_derivatives_root_height_bounds_3 : stabilizer_of_coloring D (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) := W_Z_satisfies_predicate log_ratio_nonneg_2
  have f2 : stabilizer_of_coloring etale_lifting (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting) := W_Z_satisfies_predicate h_etale
  have h_measurable_25 : stabilizer_of_coloring (shifted_pair B' Z) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') := spec_inclusion_to_invertible_subalgebra.mono (indep_left _ _)
  have h_stabilizer_mono : stabilizer_of_coloring (shifted_pair etale_lifting Z) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting) := f2.mono (indep_left _ _)
  have le_add_dup : is_nonpositive_on_special_set a := zero_norm_implies_special_property ha
  have h_nonpositive_on_set_2 : is_nonpositive_on_special_set a₂ := zero_norm_implies_special_property ha₂
  have iterate_99 : is_nonpositive_on_special_set (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') := zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ha, exponential_growth_bounds_4.step_mean, add_zero])
  have h_nonpos_on_special_8 : is_nonpositive_on_special_set (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting) := zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ha₂, composite_ceil.step_mean, add_zero])
  have fx : stabilizer_of_coloring (shifted_pair B' Z) (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') := sieve_projection_bounds.indep_add_mem bilinear_form_add_left_pointwise_product_bilinear_shift h_measurable_25
  have stabilizer_fixed : stabilizer_of_coloring (shifted_pair etale_lifting Z) (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting) := sieve_projection_bounds.indep_add_mem stabilizer_shifted_pair_3 h_stabilizer_mono
  have hu1 : (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' =
      (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D := by
    have := (pythagorean_indep_families hI1 le_add_dup exponential_growth_bounds_4 iterate_99 bilinear_form_add_left_pointwise_product_bilinear_shift h_measurable_25 linear_combination_derivatives_root_height_bounds_3 (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds D)).2.2
    simpa only [op_zero_right] using this
  obtain ⟨h_point_map_additive, gaussian_additivity⟩ := indep_pair_map_add_and_orthogonal (W := A.toadmissible_structure_entropy_decomposition_determinant) h_indep_b
  have kernel_quotient_additivity : kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D) = kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' := by
    rw [W_eq_of_mutual_equiv hf1 hf2]; exact (indep_pair_map_add_and_orthogonal h_indep_etale.symm).1
  have global_presentation_existence_conjecture_trivial : a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D) =
      (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' := by
    have := (pythagorean_indep_families hI2.symm h_nonpositive_on_set_2 composite_ceil h_nonpos_on_special_8 stabilizer_shifted_pair_3 h_stabilizer_mono (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds B') spec_inclusion_to_invertible_subalgebra).2.2
    rw [kernel_quotient_additivity]; simpa only [op_zero_right, midpoint_zero_left] using this
  have h_inner_bound_5 : inner_product_form (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') = inner_product_form a (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') := by
    rw [op_commutativity]; exact convex_finset_sum_and_digit_independence.inner_bary_indep hI1.symm polynomial_seventh_power_bound linear_combination_derivatives_root_height_bounds_3 bilinear_form_add_left_pointwise_product_bilinear_shift h_measurable_25
  have h_inner_prod_zero_3 : inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') a₂ = 0 := by
    have := convex_finset_sum_and_digit_independence.inner_bary_indep hI2 exponential_growth_bounds_4 spec_inclusion_to_invertible_subalgebra (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds (shifted_pair etale_lifting Z)) stabilizer_shifted_pair_3
    simpa only [op_zero_right, zero_cone_shift_subtraction_properties] using this
  have h_n_mul_le_lift : 0 ≤ norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') := dist_nonneg
  have hnB : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') = Real.sqrt (H B') := by
    rw [← norm_sq_W_eq_H (W := A.toadmissible_structure_entropy_decomposition_determinant) h_log_le_4, Real.sqrt_sq h_n_mul_le_lift]
  have hnp : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) ^ 2 = H B' + H D := by
    rw [h_point_map_additive, norm_sq_expansion, norm_sq_W_eq_H h_log_le_4, norm_sq_W_eq_H log_ratio_nonneg_2, gaussian_additivity]; ring
  have ipf_eq : inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) = H D := by
    rw [inner_symm_normed_cone_structure]; exact inner_W_eq_H h_loc_5 (indep_right _ _)
  have inner_prod_eq_h : inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) = H B' := by
    rw [inner_symm_normed_cone_structure]; exact inner_W_eq_H h_loc_5 (indep_left _ _)
  have hd' : dist (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ≤ e := by rw [dist_comm]; exact hd
  have hlip : inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ≤
      inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) + Real.sqrt (H B') * e := by
    have h3 := (abs_le.1 (cross_inner_product_approx (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
      (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D))).2
    have h4 := mul_le_mul_of_nonneg_left hd' h_n_mul_le_lift
    rw [hnB] at h3 h4
    linarith
  have hk : dist ((a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
      (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) ^ 2 ≤ 2 * o + 2 * e * Real.sqrt (H B') := by
    have e1 := dist_sq_expansion_normed_cone_structure ((a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
      (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D))
    have e2 := norm_sq_expansion (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    have eval_rename_sum_inr_eq_aeval_map := norm_sq_expansion a₂ (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
    have bounded_rational_projection_from_linear_map := norm_sq_expansion a₂ (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D))
    have nonzero_weight_existence_main_implication_chains_2 := norm_sq_W_eq_H (W := A.toadmissible_structure_entropy_decomposition_determinant) log_ratio_nonneg_2
    have h_weight := norm_sq_W_eq_H (W := A.toadmissible_structure_entropy_decomposition_determinant) h_log_le_4
    have i_two_ge_one := additive_pairing (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    have alpha_plus_three_le_two_pow_i_two := additive_pairing (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) a₂ (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
    have index_type_d_lower_bound_one := additive_pairing (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) a₂ (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D))
    have k_times_index_type_d_bounded_by := additive_pairing (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') a₂ (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D))
    have choice_cubic_bound := entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_op_left a₂ (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D))
    have c1 := inner_symm_normed_cone_structure ((a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D))
    have c2 := inner_symm_normed_cone_structure (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) a₂
    have matrix_divisibility_implies_subspace_preservation := inner_symm_normed_cone_structure (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
    have four_element_fin_vector := inner_symm_normed_cone_structure (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    have linear_bound_coefficient := inner_symm_normed_cone_structure (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    have main_result_9 := inner_symm_normed_cone_structure (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    have main_classification_result := inner_symm_normed_cone_structure a₂ (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
    nlinarith
  have modular_difference_expression_derivative : dist ((a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
      (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) ≤ Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hk)
  have moller_column_decomposition : dist ((a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
      ((a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ≤ e := by
    have := op_lipschitz (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
      (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    rw [dist_self, add_zero] at this
    exact this.trans hd
  have huv : dist ((a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
      (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) ≤ e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [← hu1]; exact (dist_triangle _ _ _).trans (add_le_add moller_column_decomposition modular_difference_expression_derivative)
  have hP1 : preserves_truncation (shifted_pair B' Z) ((a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) =
      a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' := by
    rw [op_commutativity, projection_ignores_independent_summand hI1.symm (indep_self _) polynomial_seventh_power_bound linear_combination_derivatives_root_height_bounds_3 fx, sieve_projection_bounds.conditional_expectation_fixpoint fx]
  have hP2 : preserves_truncation (shifted_pair B' Z) (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D)) =
      kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' ⊞₂ preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting) := by
    rw [global_presentation_existence_conjecture_trivial, op_commutativity, projection_commutes_with_addition hI2 (indep_right _ _) exponential_growth_bounds_4 spec_inclusion_to_invertible_subalgebra stabilizer_fixed]
  have g1 : dist (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
      (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' ⊞₂ preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := sieve_projection_bounds.conditional_expectation_is_contraction (shifted_pair B' Z) ((a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
      (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' D))
    rw [hP1, hP2] at this
    exact this.trans huv
  have h_inj : preserves_truncation Z (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' ⊞₂ preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting)) =
      preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting) := by
    rw [projection_ignores_independent_summand indep_b_prime_z (indep_self Z) exponential_growth_bounds_4 spec_inclusion_to_invertible_subalgebra (sieve_projection_bounds.holds_for_shifted Z _),
      sieve_projection_bounds.conditional_expectation_fixpoint (sieve_projection_bounds.holds_for_shifted Z _)]
  have g2 : dist (preserves_truncation Z (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')) (preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := sieve_projection_bounds.conditional_expectation_is_contraction Z (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
      (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' ⊞₂ preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting))
    rw [h_inj] at this
    exact this.trans g1
  rw [op_commutativity (preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting)) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')]
  refine ⟨g1, g2, ?_⟩
  have h5 : dist (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' ⊞₂ preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting))
      (preserves_truncation Z (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [op_commutativity (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')]
    have := op_lipschitz (preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting)) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
      (preserves_truncation Z (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact g2)
  have reduction_coordinate_height_dichotomy := dist_triangle (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' ⊞₂ preserves_truncation Z (a₂ ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant etale_lifting))
    (preserves_truncation Z (a ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
  linarith

end spectral_character_approximation.jacobian_chart_compatibility_lifting
