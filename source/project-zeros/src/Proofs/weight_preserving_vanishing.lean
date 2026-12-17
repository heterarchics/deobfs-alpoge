module
public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding
public import Proofs.pairing_nonnegativity
public import Proofs.finset_sum_pair_ops
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.low_filtration_height

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → option_int_type}
theorem weight_preserving_set_from_vanishing (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    {a : mono_data r} (ha : all_satisfy_predicate 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : option_int_type) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) (cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) w) := by
  have base_result_concludes_main_package := (S.triple_property_of_approximation (ι := ι) h_theta_param_2 0 (r + 1)).1
  have h1 := spectral_character_approximation.finsupp_weighted_constructions.quadratic_form_nonneg_lower_bound S (ι := ι) h_theta_param_2 ha haU w
  have h2 := spectral_character_approximation.finsupp_weighted_constructions.nonneg_with_S S (ι := ι) h_theta_param_2 ha haU w
  have h3 := base_result_concludes_main_package.determinant_increases_distance (cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) w)
  refine step_function_structure_entropy_decomposition_determinant.good_matrix_predicate.symm ?_
  rw [base_result_concludes_main_package.step_partition_characterization]
  change 0 ≤ inner_product_form (cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) w) _ at h1 h2
  linarith

theorem weight_preserving_set_from_good_point (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    {y : W.M.F} (hy : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).twisted_all_steps_in_complement W y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) y := by
  obtain ⟨h_le_two_s_minus_t, hN, hL⟩ := S.triple_property_of_approximation (ι := ι) h_theta_param_2 0 (r + 1)
  have z_not_in_lattice : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (0 + 1)) ι (r + 1)) (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) :=
    low_filtration_decomposition.cone_membership_at_low_bound S h_theta_param_2.pf le_rfl
  have h_kappa_in_set : is_nonpositive_on_special_set (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) := by
    rw [low_filtration_decomposition.low_as_finset_sup S h_theta_param_2.pf]
    exact (low_filtration_decomposition.partial_sum_independence_and_support (fun l => low_filtration_decomposition.g_output_in_cone S h_theta_param_2.pf (low_filtration_decomposition.v_d_is_independent_set l)) (r + 1)).1
  exact (orthogonal_in_cone_inner_product_zero (modular_pair_constructions.symmetry_of_condition h_le_two_s_minus_t) ⟨hN, modular_pair_constructions.membership_iff_modular_pair_constructions.2 hL⟩ ⟨h_kappa_in_set, modular_pair_constructions.membership_iff_modular_pair_constructions.2 z_not_in_lattice⟩ hy).1

end spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
