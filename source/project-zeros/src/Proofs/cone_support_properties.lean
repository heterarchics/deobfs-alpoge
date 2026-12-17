module
public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding
public import Proofs.cone_sequence_construction
public import Proofs.cone_eval_mod_p
public import Proofs.cone_decomposition_validity
public import Proofs.cone_measure_pairing
public import Proofs.projection_integrability_pairing
public import Proofs.cone_parallel_hyperplane
public import Proofs.low_filtration_height
public import Proofs.constructed_object_bounds
public import Proofs.finset_sum_pair_ops
public import Proofs.zmod_coeff_map_surjective
public import Proofs.gaussian_factor_summation
public import Proofs.antipodal_normed_cone
public import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → option_int_type}

private theorem cone_support_scalar_mul (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    additive_combinatorics_sieve.Cone.truncate_at_j 1 (t • γ) = t • additive_combinatorics_sieve.Cone.truncate_at_j 1 γ := by
  funext j μ
  simp only [additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply]
  split_ifs <;> simp

private theorem cone_localization_identity (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S 1 (fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) =
      S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
  have hcg : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (combined_subspace U) = combined_subspace U := by
    simpa using additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_scaling_idempotent (p := p) hUI (1 : ℝ≥0)
  rw [low_filtration_decomposition.low_eq_constant_vector, S.constructed_object_factors_through_evaluation h_theta_param_2.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure.g_function_construction
  refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun l => ?_)
  rw [scaled_grid_lattice.identity_coeff_at_index]
  exact (additive_combinatorics_sieve.Cone.cone_measurable_function_identity S (additive_combinatorics_sieve.measurable_weighted_measure_properties.measurable_of_measurable_set hUo.measurableSet)
    ⟨p, additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_le_p hW hUI⟩ le_rfl
    (low_filtration_decomposition.v_d_is_independent_set (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0))) hcg)

theorem cone_nonpositive_evaluation (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (δ σ : ℝ≥0) (w : option_int_type) {dirichlet_finite_generation_span_products : W.M.F} (hWp : exists_coloring_stabilizer_probabilistic_independence_bounds_3 dirichlet_finite_generation_span_products)
    (hneg : 0 ≤ inner_product_form (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) dirichlet_finite_generation_span_products) :
    inner_product_form (cone_family_by_option_int S 1 (cone_indicator_family r U δ σ) (embedding_zmod_evaluation ι r) w) dirichlet_finite_generation_span_products ≤ 0 := by
  set t : Fin (r + 1) → ℝ≥0 := fun i => δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) with t_def
  set K : ℝ≥0 := ∑ i, t i with h_k_def_2
  have weighted_sum_bound_sieve_approximation_implications : ∀ i, t i ≤ K := fun i => Finset.single_le_sum (fun j _ => (zero_le : (0 : ℝ≥0) ≤ t j)) (Finset.mem_univ i)
  have hst : additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) :=
    additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (embedding_zmod_evaluation (p := p) ι r) := cone_separation_and_measure.construction_cone_separation_and_measure_2
  have hT : cone_indicator_family r U δ σ = fun i => t i • additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U) := by
    funext i
    show additive_combinatorics_sieve.Cone.truncate_at_j 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • combined_subspace U) = _
    rw [cone_support_scalar_mul]
  have hC : all_satisfy_predicate 1 (fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) := fun _ => hst
  have hA : all_satisfy_predicate 1 (cone_indicator_family r U δ σ) := by
    rw [hT]
    exact fun i => additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions (t i) hst
  have hB : all_satisfy_predicate 1 (fun i : Fin (r + 1) => (K - t i) • additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) :=
    fun i => additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions (K - t i) hst
  have hsum : cone_indicator_family r U δ σ + (fun i : Fin (r + 1) => (K - t i) • additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) =
      K • fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U) := by
    rw [hT]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← add_smul, add_tsub_cancel_of_le (weighted_sum_bound_sieve_approximation_implications i)]
  have height_product_bound_height_invariance_and_dependence : cone_family_by_option_int S 1 (cone_indicator_family r U δ σ) (embedding_zmod_evaluation ι r) w ⊞₂
      cone_family_by_option_int S 1 (fun i : Fin (r + 1) => (K - t i) • additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) w =
      K • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
    rw [← cone_eval_additive S hA hB one_point_weighted_sum_probabilistic_independence_bounds, hsum, linear_in_first_arg S hC K one_point_weighted_sum_probabilistic_independence_bounds, cone_eval_constant_poly S hC (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds,
      cone_localization_identity S hW hUo hUI h_theta_param_2]
  have threshold_bound_4 : S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) ⊞₂ S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1) = 0 :=
    (S.triple_property_of_approximation h_theta_param_2 0 (r + 1)).1
  have h1 := additive_pairing dirichlet_finite_generation_span_products (cone_family_by_option_int S 1 (cone_indicator_family r U δ σ) (embedding_zmod_evaluation ι r) w)
    (cone_family_by_option_int S 1 (fun i : Fin (r + 1) => (K - t i) • additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) w)
  rw [height_product_bound_height_invariance_and_dependence, inner_smul_right_normed_cone_structure] at h1
  have h2 := additive_pairing dirichlet_finite_generation_span_products (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1))
  rw [threshold_bound_4, inner_zero_right_normed_cone_structure_3] at h2
  have h3 := cone_eval_pairing_nonneg S hB one_point_weighted_sum_probabilistic_independence_bounds w hWp
  rw [inner_symm_normed_cone_structure] at h3 hneg
  rw [inner_symm_normed_cone_structure]
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have h4 : (K : ℝ) * inner_product_form dirichlet_finite_generation_span_products (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith)
  linarith

end spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
