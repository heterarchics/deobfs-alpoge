module
public import Proofs.height_approximation_data
public import Proofs.averaged_smoothed_function
public import Proofs.smoothed_fourier_bounds
public import Proofs.coefficient_nnreal_shift
public import Proofs.cone_evaluation_decomposition
public import Proofs.teichmuller_cone_independence
public import Proofs.cone_pair_construction
public import Proofs.cone_partition_bounds_2
public import Proofs.cone_line_nondegeneracy
public import Proofs.cone_discrepancy_formula
public import Proofs.convex_finsum_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D)

theorem map_preserves_binary_op_additive_combinatorics_sieve (x y : W.M.F) :
    martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) (x ⊞₂ y) = martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) x ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) y := by
  have hiso : Isometry (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) : W.M.F → linear_recurrence_and_polynomial_bounds p W.M) := by
    refine Isometry.of_dist_eq fun a b => ?_
    have h1 := dist_sq_expansion_normed_cone_structure (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) a) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) b)
    have h2 := dist_sq_expansion_normed_cone_structure a b
    rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, martingale_type_via_monotone_linear_growth.frame_distance_equality, martingale_type_via_monotone_linear_growth.frame_distance_equality, martingale_type_via_monotone_linear_growth.frame_distance_equality] at h1
    rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm] at h2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)
  exact isometry_preserves_midpoint_sum hiso.lipschitz (fun a z => martingale_type_via_monotone_linear_growth.principal_smul_compat z a) (hiso.dist_eq x y)

theorem add_subadditive_norm (x y : W.M.F) : p_adic_norm_formula (x ⊞₂ y) ≤ p_adic_norm_formula x + p_adic_norm_formula y := by
  have h := shift_preserves_distance_orthogonal_shift_algebra x y 0 0
  rw [op_zero_right] at h
  exact h

theorem algebraic_inequality_bound_additive_combinatorics_sieve_3 {R P ε₁ η θ δ M : ℝ} (valuation_compat : R ^ 2 = P) (r_nonneg : 0 ≤ R) (hR : R ≤ 12 * M ^ 2) (hε0 : 0 ≤ ε₁)
    (hη : 0 ≤ η) (h_eta_witness : η + ε₁ ≤ 1) (h_siegel_exists : 0 ≤ θ) (h_theta_le_bound : θ ≤ 1) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) :
    (R + ε₁) ^ 2 - P + 2 * (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ +
      2 * η * (R + ε₁)) ≤ 200 * M ^ 2 * (η + ε₁) := by
  have omega1_relation : 0 ≤ M := by linarith
  have epsilon_minus_one_mem : ε₁ ≤ 1 := by linarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have m_le_m_sq : M ≤ M ^ 2 := by nlinarith
  have matrix_right_inverse : R * ε₁ ≤ 12 * M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hR hε0
  have matrix_left_inverse : η * R ≤ η * (12 * M ^ 2) := mul_le_mul_of_nonneg_left hR hη
  have unit_shift_lemma : ε₁ * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right (by linarith) hε0
  have local_diffeo_consequences : θ * δ ≤ θ * ε₁ := mul_le_mul_of_nonneg_left hδ h_siegel_exists
  have lift_implies_lift : θ * ε₁ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right h_theta_le_bound hε0
  have K_difference_in_span : θ * (η * M ^ 2) ≤ 1 * (η * M ^ 2) := mul_le_mul_of_nonneg_right h_theta_le_bound (mul_nonneg hη (sq_nonneg M))
  have bounded_isotropic_set_cardinality : θ * (M * ε₁) ≤ 1 * (M * ε₁) := mul_le_mul_of_nonneg_right h_theta_le_bound (mul_nonneg omega1_relation hε0)
  have ackermann_7_realization : M * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right m_le_m_sq hε0
  have ackermann_8_realization : η * ε₁ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hη
  have ackermann_9_realization : 1 * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hM2 hε0
  have ackermann_10_realization : 1 * η ≤ M ^ 2 * η := mul_le_mul_of_nonneg_right hM2 hη
  linarith

theorem quadratic_form_bound_additive_combinatorics_sieve {t d b c c' P R ε E B : ℝ} (ht : 0 ≤ t) (h1 : d ^ 2 ≤ P) (h2 : b ^ 2 ≤ (R + ε) ^ 2)
    (h3 : t * (P - E) ≤ c' - c) (h4 : (R + ε) ^ 2 - P + 2 * E ≤ B) :
    (t * d) ^ 2 + (t * b) ^ 2 - 2 * (t * c' - t * c) ≤ t ^ 2 * B := by
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have r1 := mul_le_mul_of_nonneg_left h1 t2
  have r2 := mul_le_mul_of_nonneg_left h2 t2
  have minimum_exponential_sum_implies_zero_derivative := mul_le_mul_of_nonneg_left h3 ht
  have fin24_to_fin4_integer_table := mul_le_mul_of_nonneg_left h4 t2
  nlinarith

theorem lower_bound_on_pairing_additive_combinatorics_sieve {n : ℕ} {E₁ E₂ : saturation_set → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {ε δ : ℝ}
    (β : height_approximation_data automorphic_data_structure_automorphic_equivariance_bounds n E₁ E₂ A C ε δ) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (g : equiv_relabeling_as_monodromy_matrix) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    -lift_sum_formula p n A - lift_sum_formula p n C - δ ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) (g • indexed_module_construction W I₀)) β.η := by
  obtain ⟨B, u, -, hu, hg⟩ := decomposition_of_group_action (W := W) (I₀ := I₀) (g := g) one_point_weighted_sum_probabilistic_independence_bounds
  rw [hg, map_preserves_binary_op_additive_combinatorics_sieve, hermitian_trace_form_symmetric]
  have h1 := additive_pairing β.η (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) u) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) (B.neg_2 W))
  have h2 := β.pos u hu
  have h3 := β.neg B
  rw [hermitian_trace_form_symmetric] at h2 h3
  linarith

theorem main_inequality_with_group_action (hw : prime_interval_and_condition_prop) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : height_pair_approximation_data automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (h_eta_witness : η + ε₁ ≤ 1)
    {s : OnePoint (ZMod p)} (hs : s ∉ N') {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation convolution_arg_2 convolution_arg s L L')
    {Δ : Type} [Fintype Δ] {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (pair_height_add (pair_height_add convolution_arg_2 convolution_arg) Z))
    {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] (hG : ∀ g ∈ G, loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) (w : linear_recurrence_and_polynomial_bounds p W.M)
    (hz : approximation_within_eta I₀ η ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z))
    (h_norm_bound_17 : p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ M) (h_kernel_bound_4 : p_adic_norm_formula (gamma_condition W Z) ≤ M)
    (h_obtain_9 : ∀ s' : OnePoint (ZMod p), lift_sum_formula p n (pS t lam e om n) + lift_sum_formula p n (q_sequence t lam e om n) - 6 * η * M ^ 2 ≤
      fin_sum_inclusion (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s')) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    averaged_smoothed_function_with_offset I₀ G s t.toNNReal w θ ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ≤
      averaged_smoothed_function_with_offset I₀ G s t.toNNReal w θ
          ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ gamma_condition W Z) -
        t * fin_sum_inclusion T.β.η w + t * p_adic_norm_formula w * √(200 * M ^ 2 * (η + ε₁)) := by
  classical
  obtain ⟨hE, h_mem_z_2, h_gamma_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 one_point_weighted_sum_probabilistic_independence_bounds
  have h_reg_cond : proper_analytic_action_data (pair_height_add L L') := cone_integral_insert_and_membership.cone_relation.equiv_extension_preserves_injectivity hF hE
  obtain ⟨hL₁, hL₂, h_mem_filter_6⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_reg_cond
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have applied_result : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t height_of_finite_family_nonneg
  have omega1_relation : 0 ≤ M := by linarith
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
  have h_theta_le_bound : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hε0 : 0 ≤ ε₁ := dist_nonneg.trans (T.β.h_support_dist s)
  have hi₀ : i₀ ≤ n := by
    have h1 := h.h_threshold_2
    have h2 : (0 : ℝ) ≤ 1 / (2 * e) := by have := h.chain_edge_lengths_positive; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hom : decreasing_truncated_sequence_prop n om :=
    ⟨h.iterative_join.1, h.iterative_join.2.1, h.iterative_join.2.2.1, fun m hm => h.iterative_join.2.2.2 m (hi₀.trans hm)⟩
  obtain ⟨-, -, h_w_le_m, haN⟩ := four_sequences_satisfy_property h
  have imag_lower_bound := (for_shifted_and_truncated h).2.2.1
  obtain ⟨hpS, q_in_set, -, -⟩ := for_pS_and_helpers h
  have hqp : ∀ m, ∀ μ ∈ support_interval p, q_sequence t lam e om n m μ ≤ pS t lam e om n m μ ∧
      pS t lam e om n (m + 1) μ ≤ q_sequence t lam e om n m μ := fun m μ hμ =>
    (interlacing_bounds h m (cone_defect_term_and_discrepancy.cone_element_positive hμ)).1
  have hca : ∀ m, ∀ μ ∈ support_interval p, om m μ ≤ om_plus_one_truncated om n m μ := fun m μ _ => by
    unfold om_plus_one_truncated
    split_ifs with hm
    · exact le_self_add
    · simp [hom.2.2.2 m (not_lt.1 hm)]
  have h_vanishing_lift : ∀ i μ, (om_plus_one_truncated om n i μ : ℝ) ≤ 4 * M ∧ (om i μ : ℝ) ≤ 4 * M ∧
      (inverse_matrix_is_positive t lam e om n i μ : ℝ) ≤ 4 * M ∧ (recurrence_seq t lam e om n i μ : ℝ) ≤ 4 * M := by
    intro i μ
    have hb := bound_le_self h i μ
    have ho := h.product_bound_approximation_growth_bounds i μ
    have hB : S + n + 2 ≤ 4 * M := by linarith
    refine ⟨?_, by linarith, ?_, hb.2.2.2.2.2.2.2.1.trans hB⟩
    · unfold om_plus_one_truncated
      split_ifs
      · push_cast; linarith
      · simp; linarith
    · unfold inverse_matrix_is_positive
      split_ifs
      · exact hb.2.2.2.2.2.2.1.trans hB
      · simp; linarith
  have hny : p_adic_norm_formula (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ≤ 6 * M ^ 2 :=
    convolution_smoothed_fourier_bound automorphic_data_structure_automorphic_equivariance_bounds hw hM hn hnp h_w_le_m hom (fun i μ => (h_vanishing_lift i μ).1) (fun i μ => (h_vanishing_lift i μ).2.1) h_reg_cond
  have h_pow_le_iff : p_adic_norm_formula (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ≤ 6 * M ^ 2 :=
    convolution_smoothed_fourier_bound automorphic_data_structure_automorphic_equivariance_bounds hw hM hn hnp haN imag_lower_bound (fun i μ => (h_vanishing_lift i μ).2.2.1) (fun i μ => (h_vanishing_lift i μ).2.2.2) h_reg_cond
  have h_stabilizer_fixed_pt_11 : ∀ {a : ℕ → ℝ → ℝ≥0}, decreasing_truncated_sequence_prop n a → stabilizer_of_coloring L (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a L) := fun ha =>
    ((automorphic_data_structure_automorphic_equivariance_bounds.cone_nonempty_and_members_in_E hL₁).2 _ (cone_construction_forms_cone automorphic_data_structure_automorphic_equivariance_bounds ha)).2
  have h_stabilizer_fixed_point : ∀ {a : ℕ → ℝ → ℝ≥0}, decreasing_truncated_sequence_prop n a → stabilizer_of_coloring L' (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a L') := fun ha =>
    ((automorphic_data_structure_automorphic_equivariance_bounds.cone_nonempty_and_members_in_E hL₂).2 _ (cone_construction_forms_cone automorphic_data_structure_automorphic_equivariance_bounds ha)).2
  have hsum : is_nonpositive_on_special_set (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L) := by
    rw [← P_additive_on_kernel automorphic_data_structure_automorphic_equivariance_bounds h_w_le_m haN hL₁]
    exact (cone_construction_is_cone automorphic_data_structure_automorphic_equivariance_bounds (cone_partition_and_integral_bounds.cone_closed_under_addition_cone_partition_and_integral_bounds h_w_le_m haN)).valid_implies_well_formed _ hL₁
  obtain ⟨hd, -, -⟩ := pythagorean_indep_families h_mem_filter_6 ((cone_construction_is_cone automorphic_data_structure_automorphic_equivariance_bounds h_w_le_m).valid_implies_well_formed _ hL₁) ((cone_construction_is_cone automorphic_data_structure_automorphic_equivariance_bounds haN).valid_implies_well_formed _ hL₁) hsum
    (h_stabilizer_fixed_pt_11 h_w_le_m) (h_stabilizer_fixed_pt_11 haN) (h_stabilizer_fixed_point hom) (h_stabilizer_fixed_point imag_lower_bound)
  have hdc : ∀ {a b : ℕ → ℝ → ℝ≥0}, decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n b → defect_log p n a b = defect_log p n b a := fun ha hb => by
    rw [← cone_distance_squared_formula automorphic_data_structure_automorphic_equivariance_bounds ha hb hL₁, ← cone_distance_squared_formula automorphic_data_structure_automorphic_equivariance_bounds hb ha hL₁, dist_comm]
  obtain ⟨ball_bounded_prop, hp2, norm_inv_two_rat_le_one⟩ := measurable_bounded_integrals.zero_t (p := p) hw h
  have hD : dist (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ^ 2 = (inner_product_of_Z_up p n (pS t lam e om n) (pS t lam e om n) + inner_product_of_Z_up p n (q_sequence t lam e om n) (q_sequence t lam e om n)) := by
    rw [hd, cone_distance_squared_formula automorphic_data_structure_automorphic_equivariance_bounds h_w_le_m haN hL₁, cone_distance_squared_formula automorphic_data_structure_automorphic_equivariance_bounds hom imag_lower_bound hL₂, hp2, norm_inv_two_rat_le_one, hdc imag_lower_bound hom, hdc haN h_w_le_m]
    ring
  obtain ⟨s', hs'⟩ : ∃ v : OnePoint (ZMod p), v ≠ s := by
    by_cases boolean_component_weight : s = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [boolean_component_weight]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, fun h => boolean_component_weight h.symm⟩
  have log_height_rational_bound : proportional_entries_from (K := positive_valuation_set p) p s ≠ proportional_entries_from (K := positive_valuation_set p) p s' := fun h =>
    hs' ((proportional_entries_from (K := positive_valuation_set p) p).injective h).symm
  have hX2 : p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') ^ 2 = (inner_product_of_Z_up p n (pS t lam e om n) (pS t lam e om n) + inner_product_of_Z_up p n (q_sequence t lam e om n) (q_sequence t lam e om n)) := by
    rw [← norm_sq_eq_sq_norm, cross_entropy_additivity_same_point automorphic_data_structure_automorphic_equivariance_bounds hpS hpS q_in_set q_in_set (fun m μ hμ => (hqp m μ hμ).1) (fun m μ hμ => (hqp m μ hμ).1) hE s']
  have hR : p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') ≤ 12 * M ^ 2 := by
    have h1 : dist (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ≤ p_adic_norm_formula (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') + p_adic_norm_formula (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') := by
      have h0 := dist_triangle (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') 0 (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L')
      rw [dist_comm (0 : W.M.F)] at h0
      exact h0
    have h2 : p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') = dist (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') :=
      (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) dist_nonneg two_ne_zero).1 (hX2.trans hD.symm)
    linarith
  have h_last_mul_zero : is_nonpositive_on_special_set (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') ∧ stabilizer_of_coloring (pair_height_add convolution_arg_2 convolution_arg) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') := step_function_structure_matrix_step_filtration_foundations.cone_eval_properties automorphic_data_structure_automorphic_equivariance_bounds hpS q_in_set hE s'
  have hYX : fin_sum_inclusion (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') = main_expression p t lam e om n (om_plus_one_truncated om n) om := by
    rw [cone_addition_formula automorphic_data_structure_automorphic_equivariance_bounds h_w_le_m hom hpS q_in_set hca hqp hE hF hs']
    unfold main_expression
    have e2 : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (om_plus_one_truncated om n m ⊓ om m))
        (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (pS t lam e om n m - q_sequence t lam e om n m)) =
        ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (om i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n i)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 : om_plus_one_truncated om n m ⊓ om m = om m := by
        funext μ
        simp only [Pi.inf_apply, om_plus_one_truncated, if_pos (Finset.mem_range.1 hm)]
        exact inf_eq_right.2 le_self_add
      rw [h1]
      rfl
    rw [e2]
    rfl
  have h_sum_elim_eq : measurable_wrt L (pair_height_add convolution_arg_2 convolution_arg) ∧ measurable_wrt L' (pair_height_add convolution_arg_2 convolution_arg) := by
    rcases id hF with ⟨g, -, hL, hL', -⟩
    refine ⟨fun ω ω' hω => ?_, fun ω ω' hω => ?_⟩ <;>
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hω
      simp only [hL, hL', linear_combination_of_evaluations, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2]
  have stabilizer_shifted : stabilizer_of_coloring (pair_height_add convolution_arg_2 convolution_arg) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') :=
    (fixed_set_of_cocycle_nonempty_closed (pair_height_add convolution_arg_2 convolution_arg)).1.box _ (stabilizer_of_coloring.mono (h_stabilizer_fixed_pt_11 h_w_le_m) h_sum_elim_eq.1) _ (stabilizer_of_coloring.mono (h_stabilizer_fixed_point hom) h_sum_elim_eq.2)
  have inner_product_eq : fin_sum_inclusion ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') = fin_sum_inclusion (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') := by
    have h0 := (pythagorean_indep_families h_gamma_bound.symm (loc_implies_of_construction h_mem_z_2.1) convex_finset_sum_and_digit_independence.zero_is_in_cone
      (by rw [op_zero_right]; exact loc_implies_of_construction h_mem_z_2.1) (W_Z_satisfies_predicate h_mem_z_2.1) ((fixed_set_of_cocycle_nonempty_closed Z).1.zero) stabilizer_shifted h_last_mul_zero.2).2.1
    rw [inner_zero_right_normed_cone_structure_3, zero_add, midpoint_zero_left] at h0
    rw [op_commutativity (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') (gamma_condition W Z), h0]
  have bound_monotone_exponent : ∀ g : G, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) T.β.η - T.β.η.digit_weighted_with_piecewise_gamma ≤ t * (main_expression p t lam e om n (om_plus_one_truncated om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((lift_sum_formula p n (pS t lam e om n) + lift_sum_formula p n (q_sequence t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') + ε₁)) := by
    intro g
    have h2 := triangle_inequality_circumradius_bound p log_height_rational_bound (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) 0 T.β.property_2
    rw [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, op_zero_right, add_zero] at h2
    have h3 := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation T.β.η (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)))) (proportional_entries_from (K := positive_valuation_set p) p s')
    rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, hermitian_trace_form_symmetric (T.β.η.box_sum_over_finite_set _), inner_smul_left_nnreal, applied_result] at h3
    have h4 := translation_distance_inequality (hG g g.2) hz θ (y := (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')))
    have hfX : dist (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') ≤ ε₁ := T.β.h_support_dist s'
    have h5 := (abs_le.1 (cross_inner_product_approx ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s'))).2
    have reduction_coordinate_height_dichotomy := (abs_le.1 (cross_inner_product_approx (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s'))).1
    have hnz : p_adic_norm_formula ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ≤ 6 * M ^ 2 + M := (add_subadditive_norm _ _).trans (by linarith)
    have bounded_integer_matrix_span : p_adic_norm_formula (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) ≤ dist (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') + p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') := dist_triangle _ _ _
    have e1 : p_adic_norm_formula ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) * dist (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') ≤ (6 * M ^ 2 + M) * ε₁ :=
      mul_le_mul hnz hfX dist_nonneg (by positivity)
    have e2 : p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) * dist (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') ≤ M * ε₁ := mul_le_mul h_norm_bound_17 hfX dist_nonneg omega1_relation
    have g_inverse_lipschitz := h_obtain_9 s'
    rw [inner_product_eq, hYX] at h5
    have eventually_property_c_at_top : fin_sum_inclusion (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)) (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) ≤ (main_expression p t lam e om n (om_plus_one_truncated om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((lift_sum_formula p n (pS t lam e om n) + lift_sum_formula p n (q_sequence t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') + ε₁)) := by
      have m1 := mul_le_mul_of_nonneg_left
        (show (lift_sum_formula p n (pS t lam e om n) + lift_sum_formula p n (q_sequence t lam e om n)) - 6 * η * M ^ 2 - M * ε₁ ≤ fin_sum_inclusion (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) by linarith) h_siegel_exists
      have double_poly_map := mul_le_mul_of_nonneg_left (show p_adic_norm_formula (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) ≤ p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') + ε₁ by linarith)
        (show (0 : ℝ) ≤ 2 * η by linarith)
      linarith
    have ad_J_is_idempotent_cubed := mul_le_mul_of_nonneg_left eventually_property_c_at_top height_of_finite_family_nonneg
    linarith
  have diag_conjugator_low_eigenvalue : ∀ g : G, t * (main_expression p t lam e om n (inverse_matrix_is_positive t lam e om n) (recurrence_seq t lam e om n) - ε₁) + t * θ * (-lift_sum_formula p n (pS t lam e om n) - lift_sum_formula p n (q_sequence t lam e om n) - δ) ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) T.β.η - T.β.η.digit_weighted_with_piecewise_gamma := by
    intro g
    have hr := T.zero_t s hs L L' hF
    simp only [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_singleton] at hr
    rw [box_equivariant, box_equivariant]
    have c1 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit T.β.η (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ t.toNNReal • gamma_condition W Z)
      (t.toNNReal • (θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)))
    have c2 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit T.β.η (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L')) (t.toNNReal • gamma_condition W Z)
    have prime_int_p : 0 ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) (t.toNNReal • gamma_condition W Z)) T.β.η := by
      rw [martingale_type_via_monotone_linear_growth.principal_smul_compat, inner_smul_left_nnreal]
      exact mul_nonneg (NNReal.coe_nonneg _) (T.β.pos _ (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (W_Z_satisfies_predicate h_mem_z_2.1) h_mem_z_2.1))
    have hng : fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) (t.toNNReal • (θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)))) T.β.η =
        t * θ * fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)) T.β.η := by
      rw [martingale_type_via_monotone_linear_growth.principal_smul_compat, martingale_type_via_monotone_linear_growth.principal_smul_compat, inner_smul_left_nnreal, inner_smul_left_nnreal, applied_result]
      ring
    have hn := lower_bound_on_pairing_additive_combinatorics_sieve automorphic_data_structure_automorphic_equivariance_bounds T.β I₀ (g : equiv_relabeling_as_monodromy_matrix) h_mem_z_2.1
    have hn' := mul_le_mul_of_nonneg_left hn (mul_nonneg height_of_finite_family_nonneg h_siegel_exists)
    linarith
  have four_arg_typed_product := algebraic_inequality_bound_additive_combinatorics_sieve_3 hX2 (norm_nonneg_normed_cone_structure_3 _) hR hε0 hη h_eta_witness h_siegel_exists h_theta_le_bound hδ hM
  have hgb : ∀ g : G, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) w ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) w +
        (-(t * fin_sum_inclusion T.β.η w) + t * p_adic_norm_formula w * √(200 * M ^ 2 * (η + ε₁))) := by
    intro g
    have hu := bound_monotone_exponent g
    have hl := diag_conjugator_low_eigenvalue g
    have hasFDeriv_re_of_hasDerivAt := martingale_type_via_monotone_linear_growth.eval_triangle_inequality_martingale_evaluation_projection_properties (t.toNNReal • T.β.η) w (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)))
      (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)))
    rw [martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, inner_smul_left_nnreal, norm_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal, applied_result] at hasFDeriv_re_of_hasDerivAt
    have iterated_deriv_eq : dist (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)) (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)) ≤ dist (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') := by
      have a1 := shift_preserves_distance_orthogonal_shift_algebra ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) (θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)) ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ gamma_condition W Z) (θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))
      have a2 := shift_preserves_distance_orthogonal_shift_algebra (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') (gamma_condition W Z) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') (gamma_condition W Z)
      rw [dist_self, add_zero] at a1 a2
      exact a1.trans a2
    have hnb : p_adic_norm_formula T.β.η ≤ p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') + ε₁ := by
      have bound_iterated := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation T.β.η T.β.η (proportional_entries_from (K := positive_valuation_set p) p s')
      rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at bound_iterated
      have k_leq_R_bound : p_adic_norm_formula T.β.η ≤ p_adic_norm_formula (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) := (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 bound_iterated
      have card_le_two_pow_T : p_adic_norm_formula (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) ≤ dist (T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s')) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') + p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') := dist_triangle _ _ _
      linarith [T.β.h_support_dist s']
    have q_bracket_bound : dist (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)) (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)) ^ 2 ≤ (inner_product_of_Z_up p n (pS t lam e om n) (pS t lam e om n) + inner_product_of_Z_up p n (q_sequence t lam e om n) (q_sequence t lam e om n)) := hD ▸ pow_le_pow_left₀ dist_nonneg iterated_deriv_eq 2
    have pm_identity : p_adic_norm_formula T.β.η ^ 2 ≤ (p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') + ε₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hnb 2
    have monic_root_height_bound : t * (main_expression p t lam e om n (inverse_matrix_is_positive t lam e om n) (recurrence_seq t lam e om n) - main_expression p t lam e om n (om_plus_one_truncated om n) om) = t * (inner_product_of_Z_up p n (pS t lam e om n) (pS t lam e om n) + inner_product_of_Z_up p n (q_sequence t lam e om n) (q_sequence t lam e om n)) := by rw [ball_bounded_prop]
    have ev_negation_identity : t * ((inner_product_of_Z_up p n (pS t lam e om n) (pS t lam e om n) + inner_product_of_Z_up p n (q_sequence t lam e om n) (q_sequence t lam e om n)) - (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ + 2 * η * (p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') + ε₁))) ≤ martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) T.β.η -
        martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) T.β.η := by
      linarith
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hQ := quadratic_form_bound_additive_combinatorics_sieve height_of_finite_family_nonneg q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product
    have hs1 := (Real.sqrt_le_sqrt hQ).trans_eq
      (show √(t ^ 2 * (200 * M ^ 2 * (η + ε₁))) = t * √(200 * M ^ 2 * (η + ε₁)) by rw [Real.sqrt_mul t2, Real.sqrt_sq height_of_finite_family_nonneg])
    have pfaffian_as_determinant_of_submatrix := mul_le_mul_of_nonneg_right hs1 (norm_nonneg_normed_cone_structure_3 w)
    linarith
  unfold averaged_smoothed_function_with_offset
  calc (𝔼 g : G, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) w)
      ≤ 𝔼 g : G, (martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p s) (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L') ⊞₂ gamma_condition W Z) ⊞₂ θ • ((g : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) w +
          (-(t * fin_sum_inclusion T.β.η w) + t * p_adic_norm_formula w * √(200 * M ^ 2 * (η + ε₁)))) :=
        Finset.expect_le_expect fun g _ => hgb g
    _ = _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      ring

end additive_combinatorics_sieve
