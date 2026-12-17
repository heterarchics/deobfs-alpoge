module
public import Proofs.additive_sieve_inequalities_2
public import Proofs.shifted_convolution_evaluation
public import Proofs.norm_shift_distance
public import Proofs.sequence_bounds_monotone
public import Proofs.cone_shift_invariance_2
public import Proofs.cone_pair_construction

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

private theorem convolution_translation_distance_nonexpansive (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  have h := shift_preserves_distance_orthogonal_shift_algebra x y x y'
  simpa using h

private theorem shifted_convolution_decomposition_additive_combinatorics_sieve {n : ℕ} (a c : ℕ → ℝ → ℝ≥0) (convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)) (s : ZMod p) :
    cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n a c convolution_arg_2 convolution_arg (s : OnePoint (ZMod p)) =
      mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a (fun o => convolution_arg_2 o + (((s.val : ℕ) : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n c convolution_arg := by
  simp only [Int.cast_natCast]
  rfl

private theorem shifted_convolution_in_set {n : ℕ} {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {h_complexity_nn ϱ : ℝ}
    (hH : diophantine_approximation_condition_additive_combinatorics_sieve automorphic_data_structure_automorphic_equivariance_bounds n I₀ ![convolution_arg_2, convolution_arg] h_complexity_nn ϱ) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (product_ge_one : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (h_c_bound_5 : ∀ i μ, (c i μ : ℝ) ≤ ϱ) (s : ZMod p) :
    approximation_within_eta I₀ h_complexity_nn (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n a c convolution_arg_2 convolution_arg (s : OnePoint (ZMod p))) := by
  have h := hH a c ha hc product_ge_one h_c_bound_5 ((s.val : ℕ) : ℤ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [shifted_convolution_decomposition_additive_combinatorics_sieve]
  exact h

private theorem coefficient_subtraction_identity {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    (fun i μ => shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n i μ - e.toNNReal) = w_sequence t lam e om n ∧
      (fun i μ => shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ - e.toNNReal) = sequence_x t lam e om n := by
  obtain ⟨hu1, hu2, -, -⟩ := for_shifted_and_truncated h
  obtain ⟨-, -, hx1, hx2⟩ := for_pS_and_helpers h
  have he : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.chain_edge_lengths_positive.le
  refine ⟨funext fun i => funext fun μ => ?_, funext fun i => funext fun μ => ?_⟩
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := pS_and_helpers_equal_reference_quantities h hμ i
        obtain ⟨x_eq_phi_zero, -, huX, -, -⟩ := hc hi
        have hpp := (langlands_T_sequence_bounds.max_difference_identification (holds_sequence_construction_and_weighted_identities h hμ) i hi).1
        apply NNReal.eq
        rw [NNReal.coe_sub_def, huX, x_eq_phi_zero, he, ← hpp]
        simp only [langlands_T_sequence_bounds.coefficient_true_branch]
        congr 1
        ring
      · have h1 : shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n i μ = 0 := by simp [shifted_by_half_sequence_construction_and_weighted_identities_2, approx_star, hμ]
        have h2 : w_sequence t lam e om n i μ = 0 := by simp [w_sequence, approx_star, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu1.2.2.2 i hi, hx1.2.2.2 i hi]
      simp
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := pS_and_helpers_equal_reference_quantities h hμ i
        obtain ⟨-, h_eval_nonzero_3, -, false_side_subset, -⟩ := hc hi
        have hpp := (langlands_T_sequence_bounds.max_difference_identification (holds_sequence_construction_and_weighted_identities h hμ) i hi).2
        apply NNReal.eq
        rw [NNReal.coe_sub_def, false_side_subset, h_eval_nonzero_3, he, ← hpp]
        simp only [langlands_T_sequence_bounds.coefficient_true_branch]
        congr 1
        ring
      · have h1 : shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ = 0 := by simp [shifted_by_half_sequence_construction_and_weighted_identities_3, approx_star, hμ]
        have h2 : sequence_x t lam e om n i μ = 0 := by simp [sequence_x, approx_star, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu2.2.2.2 i hi, hx2.2.2.2 i hi]
      simp

private theorem convolution_scaling_commutes {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om)
    {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) (s : OnePoint (ZMod p)) :
    probabilistic_independence_bounds.predicate_monotone_in_radius_v2 W e.toNNReal (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg s) =
      cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg s := by
  obtain ⟨hu1, hu2, -, -⟩ := for_shifted_and_truncated h
  have hc := cone_shift_subtraction automorphic_data_structure_automorphic_equivariance_bounds hu1 hu2 e.toNNReal (single_update_comb_eq h_box_reduction s).1
  obtain ⟨hX, hY⟩ := coefficient_subtraction_identity h
  rw [hX, hY] at hc
  exact hc

private theorem sqrt_bound_inequality_additive_combinatorics_sieve {M x η h_complexity_nn : ℝ} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η)
    (h_nonneg_22 : 0 ≤ h_complexity_nn) (hxd : h_complexity_nn + 2 * η ≤ x) :
    √(200 * M ^ 2 * x) + 9 * h_complexity_nn + 6 * η ≤ 100 * M ^ 2 * √x := by
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hxs : x ≤ √x := by nlinarith
  have omega1_relation : 0 ≤ M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hR : √(200 * M ^ 2 * x) ≤ 15 * M * √x := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hx0]
    nlinarith [sq_nonneg M]
  have h1 : 15 * M * √x ≤ 15 * M ^ 2 * √x := by nlinarith
  have h2 : 9 * h_complexity_nn + 6 * η ≤ 9 * (M ^ 2 * √x) := by nlinarith
  nlinarith

theorem s_plus_U13_bound (hw : prime_interval_and_condition_prop) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg))
    {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η h_complexity_nn ϱ : ℝ} (T : height_pair_approximation_data automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e k om N' ε₁ δ)
    (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t)
    {v : ℤ} (hs : ((v : ZMod p) : OnePoint (ZMod p)) ∉ N') {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {L L' : saturation_set → ℤ}
    (main_structure_graded_algebra_evaluation_complex : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) (hη : 0 ≤ η) (h_nonneg_22 : 0 ≤ h_complexity_nn) (h_eta_witness : h_complexity_nn + 2 * η + ε₁ ≤ 1)
    (hH : diophantine_approximation_condition_additive_combinatorics_sieve automorphic_data_structure_automorphic_equivariance_bounds n I₀ ![convolution_arg_2, convolution_arg] h_complexity_nn ϱ) (h_kernel_cond : S + n + 2 ≤ ϱ)
    {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] (hG : ∀ g ∈ G, loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) (w : linear_recurrence_and_polynomial_bounds p W.M)
    (h_norm_bound_17 : p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) + 1 ≤ M)
    (hpr : dist (Lift.proj_fixed_points G (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexed_module_construction W I₀))
        (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexed_module_construction W I₀)) ≤ h_complexity_nn) :
    (averaged_smoothed_function_with_offset I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg) ⊞₂ gamma_condition W L) +
      averaged_smoothed_function_with_offset I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg) ⊞₂
          gamma_condition W L')) / 2 ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p ((v : ZMod p) : OnePoint (ZMod p)))
          (t.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p))) w -
        t * fin_sum_inclusion T.β.η w + t * p_adic_norm_formula w * (100 * M ^ 2 * √(h_complexity_nn + 2 * η + ε₁)) := by
  have height_of_finite_family_nonneg : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith)
  have he0 : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.chain_edge_lengths_positive.le
  have hε₁ : 0 ≤ ε₁ := le_trans dist_nonneg (T.β.h_support_dist OnePoint.infty)
  have hw0 : 0 ≤ p_adic_norm_formula w := norm_nonneg_normed_cone_structure_3 w
  have h_l_zero_2 : 0 ≤ t * p_adic_norm_formula w := mul_nonneg (by linarith) hw0
  have eta_le_one_2 : η ≤ 1 := by linarith
  have index_le_n_2 : i₀ ≤ n := by
    have h2_applied : (0 : ℝ) < 1 / (2 * e) := one_div_pos.mpr (by linarith [h.chain_edge_lengths_positive])
    have : (i₀ : ℝ) ≤ n := by linarith [h.h_threshold_2]
    exact_mod_cast this
  have hom : decreasing_truncated_sequence_prop n om :=
    ⟨h.iterative_join.1, h.iterative_join.2.1, h.iterative_join.2.2.1, fun m hm => h.iterative_join.2.2.2 m (le_trans index_le_n_2 hm)⟩
  have hθ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [he0]
    linarith [h.degree_bound_under_map_over_morphism]
  have hcast : ((v + p : ℤ) : ZMod p) = (v : ZMod p) := by push_cast; simp
  have le_2 : S + n ≤ ϱ := by linarith
  have h_coe_to_nnreal_le : S + n + 2 ≤ ϱ := h_kernel_cond
  obtain ⟨hu1, hu2, -, -⟩ := for_shifted_and_truncated h
  obtain ⟨-, -, hx1, hx2⟩ := for_pS_and_helpers h
  obtain ⟨hA, hA', h_linear_map_2, h_cone_bound_2⟩ := main_structure_graded_algebra_evaluation_complex.cone_approximation_bounds automorphic_data_structure_automorphic_equivariance_bounds hH hw h le_2 h_box_reduction
  obtain ⟨hB, hB'⟩ := main_structure_graded_algebra_evaluation_complex.convolution_shift_identity_lifted_convolution_and_cone_approximation automorphic_data_structure_automorphic_equivariance_bounds hw hom h_box_reduction
  obtain ⟨hl, hl'⟩ := main_structure_graded_algebra_evaluation_complex.exists_nonzero_scalar_proportionality automorphic_data_structure_automorphic_equivariance_bounds hw h h_box_reduction
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hZ'⟩ := main_structure_graded_algebra_evaluation_complex.lifted_pairs_measurable
  obtain ⟨hN, hN'⟩ := main_structure_graded_algebra_evaluation_complex.weight_mass_upper_bound
  have h_obtain_9 := main_structure_graded_algebra_evaluation_complex.lower_bound_on_convoluted_energy automorphic_data_structure_automorphic_equivariance_bounds hw h h_box_reduction hM hn hnp hSM hη
  have reduction_coordinate_height_dichotomy : 6 * η * M ^ 2 ≤ 6 * (h_complexity_nn + 2 * η) * M ^ 2 := by
    have := sq_nonneg M
    nlinarith
  have top_val_ineq : ∀ s' : OnePoint (ZMod p), lift_sum_formula p n (pS t lam e om n) + lift_sum_formula p n (q_sequence t lam e om n) -
      6 * (h_complexity_nn + 2 * η) * M ^ 2 ≤ fin_sum_inclusion (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg s') :=
    fun s' => le_trans (by linarith) (h_obtain_9 s')
  have spectrum_map_composition := shift_preserves_nonvanishing convolution_arg_2 convolution_arg v
  have zmod_two_2 : cone_relation convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) convolution_arg := by
    have := shift_preserves_nonvanishing convolution_arg_2 convolution_arg (v + p)
    rwa [hcast] at this
  have nonvanishing_period : p_adic_norm_formula (gamma_condition W main_structure_graded_algebra_evaluation_complex.integer_vector) ≤ M := by linarith
  have h_norm_le_m : p_adic_norm_formula (gamma_condition W main_structure_graded_algebra_evaluation_complex.lifted_pair_second) ≤ M := by linarith
  have norm_le_bound_2 : p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ M := by linarith
  have h_eta_in_span : 0 ≤ h_complexity_nn + 2 * η := by linarith
  rw [hB] at hA
  rw [hB'] at hA'
  have r1 := main_inequality_with_group_action automorphic_data_structure_automorphic_equivariance_bounds hw h T hδ hM hn hnp hSM ht h_eta_in_span h_eta_witness hs spectrum_map_composition (Z := main_structure_graded_algebra_evaluation_complex.integer_vector) one_point_weighted_sum_probabilistic_independence_bounds hG w hA norm_le_bound_2 nonvanishing_period
    top_val_ineq hθ
  have r2 := main_inequality_with_group_action automorphic_data_structure_automorphic_equivariance_bounds hw h T hδ hM hn hnp hSM ht h_eta_in_span h_eta_witness hs zmod_two_2 (Z := main_structure_graded_algebra_evaluation_complex.lifted_pair_second) hZ' hG w hA' norm_le_bound_2
    h_norm_le_m top_val_ineq hθ
  rw [hl] at r1
  rw [hl'] at r2
  have minimizer_stability : ∀ (θ : ℝ≥0) (u u' : W.M.F), averaged_smoothed_function_with_offset I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u ≤
      averaged_smoothed_function_with_offset I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u' + t * p_adic_norm_formula w * dist u u' := by
    intro θ u u'
    have := averaged_smoothed_offset_lipschitz (I₀ := I₀) (G := G) (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal)
      (w := w) θ u u'
    rw [height_of_finite_family_nonneg] at this
    linarith
  have e1 := minimizer_stability (1 / 2 + e.toNNReal)
    ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg) ⊞₂ gamma_condition W L)
    ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg) ⊞₂
      gamma_condition W (pair_height_add main_structure_graded_algebra_evaluation_complex.E₁ main_structure_graded_algebra_evaluation_complex.R))
  have d1 := (convolution_translation_distance_nonexpansive (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (fun o => convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) ⊞₂
    mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg) _ _).trans main_structure_graded_algebra_evaluation_complex.Z_satisfies_relation
  rw [hB] at e1 d1
  have e2 := minimizer_stability (1 / 2 + e.toNNReal)
    ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg) ⊞₂ gamma_condition W L')
    ((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg) ⊞₂
      gamma_condition W (pair_height_add (fun o => main_structure_graded_algebra_evaluation_complex.E₁ o + (p : ZMod (p ^ (n + 1))) * main_structure_graded_algebra_evaluation_complex.E₂ o) main_structure_graded_algebra_evaluation_complex.R'))
  have d2 := (convolution_translation_distance_nonexpansive (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (fun o => convolution_arg_2 o + ((v + p : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂
    mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg) _ _).trans main_structure_graded_algebra_evaluation_complex.conjugation_integrality_conclusion
  rw [hB'] at e2 d2
  have m := norm_convexity_midpoint (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG h_linear_map_2 h_cone_bound_2
    (1 / 2 + e.toNNReal)
  rw [main_structure_graded_algebra_evaluation_complex.midpoint_cone_decomposition automorphic_data_structure_automorphic_equivariance_bounds hw h h_box_reduction, height_of_finite_family_nonneg] at m
  have f := minimizer_stability (1 / 2 + e.toNNReal)
    (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • gamma_condition W (fun o => (main_structure_graded_algebra_evaluation_complex.E₁ o, convolution_arg o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)))
    (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀))
  have relation_monotone_zero_level : dist (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • gamma_condition W (fun o => (main_structure_graded_algebra_evaluation_complex.E₁ o, convolution_arg o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)))
      (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ η := by
    refine (convolution_translation_distance_nonexpansive _ _ _).trans ?_
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    have := main_structure_graded_algebra_evaluation_complex.dist_bound_3
    push_cast
    linarith [dist_nonneg (x := gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) (y := gamma_condition W (fun o => (main_structure_graded_algebra_evaluation_complex.E₁ o, convolution_arg o, main_structure_graded_algebra_evaluation_complex.R o, main_structure_graded_algebra_evaluation_complex.R' o)))]
  have hu0 := shifted_convolution_in_set automorphic_data_structure_automorphic_equivariance_bounds hH hu1 hu2 (fun i μ => (bound_le_self h i μ).2.2.2.2.1.trans h_coe_to_nnreal_le)
    (fun i μ => (bound_le_self h i μ).2.2.2.2.2.1.trans h_coe_to_nnreal_le) (v : ZMod p)
  have hx0 := shifted_convolution_in_set automorphic_data_structure_automorphic_equivariance_bounds hH hx1 hx2 (fun i μ => (bound_le_self h i μ).2.2.1.trans h_coe_to_nnreal_le)
    (fun i μ => (bound_le_self h i μ).2.2.2.1.trans h_coe_to_nnreal_le) (v : ZMod p)
  have hf := norm_half_shift_bound (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hu0
    e.toNNReal
  rw [height_of_finite_family_nonneg] at hf
  have hIP : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) convolution_arg_2 convolution_arg ((v : ZMod p) : OnePoint (ZMod p))) :=
    (step_function_structure_matrix_step_filtration_foundations.cone_eval_properties automorphic_data_structure_automorphic_equivariance_bounds hu1 hu2 h_box_reduction _).2.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_box_reduction.1
  have c := norm_lift_distance_bound (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hIP hu0
    e.toNNReal (by rw [convolution_scaling_commutes automorphic_data_structure_automorphic_equivariance_bounds h h_box_reduction]; exact hx0) hpr
  rw [convolution_scaling_commutes automorphic_data_structure_automorphic_equivariance_bounds h h_box_reduction, height_of_finite_family_nonneg] at c
  have h_sum_bound_4 := sqrt_bound_inequality_additive_combinatorics_sieve hM (by linarith : 0 ≤ h_complexity_nn + 2 * η + ε₁) h_eta_witness hη h_nonneg_22 (by linarith)
  have key : t * p_adic_norm_formula w * √(200 * M ^ 2 * (h_complexity_nn + 2 * η + ε₁)) + 9 * (t * p_adic_norm_formula w * h_complexity_nn) + 6 * (t * p_adic_norm_formula w * η) ≤
      t * p_adic_norm_formula w * (100 * M ^ 2 * √(h_complexity_nn + 2 * η + ε₁)) := by
    calc _ = t * p_adic_norm_formula w * (√(200 * M ^ 2 * (h_complexity_nn + 2 * η + ε₁)) + 9 * h_complexity_nn + 6 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_sum_bound_4 h_l_zero_2
  have valuation_ring_result_2 := mul_le_mul_of_nonneg_left d1 h_l_zero_2
  have n_k_plus_deriv_le_degree_bound := mul_le_mul_of_nonneg_left d2 h_l_zero_2
  have df' := mul_le_mul_of_nonneg_left relation_monotone_zero_level h_l_zero_2
  linarith

end additive_combinatorics_sieve
