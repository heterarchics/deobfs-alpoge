module
public import Proofs.gauss_sum_measure_construction
public import Proofs.boxsum_distance_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_data
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D} {n : ℕ}
  {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset pair_index_type_entropy_decomposition_determinant}
  {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → saturation_set → ℤ} {ε₁ δ' δ M η h_complexity_nn ζ ρ : ℝ}

theorem boxsum_norm_bound (F : main_hypothesis_structure_distance_bound_and_measure_construction automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_complexity_nn ζ ρ) :
    p_adic_norm_formula (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg) ≤ 6 * M ^ 2 := by
  have hb := for_composite_functions F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine convolution_smoothed_fourier_bound automorphic_data_structure_automorphic_equivariance_bounds F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ => ?_) (fun i μ => ?_) F.equiv_extension_preserves_injectivity
  · have := (bound_le_self F.hyps i μ).2.2.2.2.2.2.2.2.1
    show (additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t lam) e om i μ : ℝ) ≤ 4 * M
    linarith
  · have := (bound_le_self F.hyps i μ).2.2.2.2.2.2.2.2.2
    show (additive_combinatorics_sieve.error_bound_no_gamma e om i μ : ℝ) ≤ 4 * M
    linarith

theorem pair_sum_fourth_power_bound (F : main_hypothesis_structure_distance_bound_and_measure_construction automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_complexity_nn ζ ρ) :
    inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + inner_product_of_Z_up p n (base_error_term e om) (base_error_term e om) ≤ 36 * M ^ 4 := by
  have hb := for_composite_functions F.hyps
  have h := Cone.step_function_structure_matrix_step_filtration_foundations.norm_squared_formula_cone_pair_construction_and_distance automorphic_data_structure_automorphic_equivariance_bounds (a := composition_measurable_bounded_integrals t lam e om) (c := base_error_term e om) hb.1 hb.2 F.equiv_extension_preserves_injectivity
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [zero_index_decomposition] at h
  have reduction_coordinate_height_dichotomy := boxsum_norm_bound F
  have h0 := norm_nonneg_normed_cone_structure_3 (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg)
  rw [← h]
  calc p_adic_norm_formula (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (composition_measurable_bounded_integrals t lam e om) convolution_arg_2 ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (base_error_term e om) convolution_arg) ^ 2 ≤ (6 * M ^ 2) ^ 2 := by gcongr
    _ = 36 * M ^ 4 := by ring

theorem main_distance_bound_additive_combinatorics_sieve (F : main_hypothesis_structure_distance_bound_and_measure_construction automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_complexity_nn ζ ρ) (θ : Θ × G) (Z : W.M.F) (one_point_weighted_sum_probabilistic_independence_bounds : dist (gamma_condition W (Lv (ν θ.1))) Z ≤ η) :
    dist (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • ((convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold combined_measure_element
  rw [normed_smul_metric_space.dist_smul_nnreal, Real.coe_toNNReal _ (by linarith)]
  have h1 := shift_preserves_distance_orthogonal_shift_algebra (convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg ⊞₂ gamma_condition W ((Lv ∘ ν) θ.1))
    ((1 / 2 + e.toNNReal) • ((θ.2 : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀)) (convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction W I₀))
  have h2 := shift_preserves_distance_orthogonal_shift_algebra (convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg) (gamma_condition W ((Lv ∘ ν) θ.1)) (convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg) Z
  have hZ' : dist (gamma_condition W ((Lv ∘ ν) θ.1)) Z ≤ η := one_point_weighted_sum_probabilistic_independence_bounds
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem existence_approximation_within_eta (F : main_hypothesis_structure_distance_bound_and_measure_construction automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_complexity_nn ζ ρ) (θ : Θ × G) :
    ∃ y : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 y ∧ dist (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e I₀ G (Lv ∘ ν) θ)
      (t.toNNReal • (((mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n)
          (fun o => convolution_arg_2 o + ((sl (ν θ.1) : ℤ) : ZMod (p ^ n)) * convolution_arg o) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg) ⊞₂ y) ⊞₂
        (langlands_T_sequence_bounds.coefficient_true_branch e).toNNReal • (⟨(θ.2 : equiv_relabeling_as_monodromy_matrix), I₀⟩ : partition_block).neg_2 W)) ≤ t * η := by
  have hom : decreasing_truncated_sequence_prop n om := by
    refine Cone.cone_monotonicity_and_distance_bounds.cone_condition_monotone_in_n F.hyps.iterative_join ?_
    have h1 := F.hyps.h_threshold_2
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.chain_edge_lengths_positive; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [indep_exists_structure, to_nn_real_shift F.hyps.chain_edge_lengths_positive.le]
  obtain ⟨v, L', h⟩ := F.lifts.h_domination θ.1
  rcases h with ⟨boolean_component_weight, ⟨main_structure_graded_algebra_evaluation_complex⟩⟩ | ⟨boolean_component_weight, ⟨main_structure_graded_algebra_evaluation_complex⟩⟩
  · have hl : Loc main_structure_graded_algebra_evaluation_complex.integer_vector := main_structure_graded_algebra_evaluation_complex.lifted_pairs_measurable.1.1.comp Prod.snd
    refine ⟨gamma_condition W main_structure_graded_algebra_evaluation_complex.integer_vector, (W_Z_satisfies_predicate hl).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hl, ?_⟩
    rw [← boolean_component_weight, ← (main_structure_graded_algebra_evaluation_complex.convolution_shift_identity_lifted_convolution_and_cone_approximation automorphic_data_structure_automorphic_equivariance_bounds F.hw hom F.equiv_extension_preserves_injectivity).1, shift_invariant_convolution automorphic_data_structure_automorphic_equivariance_bounds F.equiv_extension_preserves_injectivity hom]
    exact main_distance_bound_additive_combinatorics_sieve F θ _ main_structure_graded_algebra_evaluation_complex.Z_satisfies_relation
  · have hl : Loc main_structure_graded_algebra_evaluation_complex.lifted_pair_second := main_structure_graded_algebra_evaluation_complex.lifted_pairs_measurable.2.1.comp Prod.snd
    refine ⟨gamma_condition W main_structure_graded_algebra_evaluation_complex.lifted_pair_second, (W_Z_satisfies_predicate hl).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hl, ?_⟩
    rw [← boolean_component_weight, ← (main_structure_graded_algebra_evaluation_complex.convolution_shift_identity_lifted_convolution_and_cone_approximation automorphic_data_structure_automorphic_equivariance_bounds F.hw hom F.equiv_extension_preserves_injectivity).2, shift_invariant_convolution automorphic_data_structure_automorphic_equivariance_bounds F.equiv_extension_preserves_injectivity hom]
    exact main_distance_bound_additive_combinatorics_sieve F θ _ main_structure_graded_algebra_evaluation_complex.conjugation_integrality_conclusion

end additive_combinatorics_sieve.Field.field_galois_approximation.field_data
