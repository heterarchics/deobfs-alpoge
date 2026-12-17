module
public import Proofs.cone_separation_identity
public import Proofs.gauss_sum_pairing_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem separation_under_vanishing_condition (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {u v : option_int_type} (huv : option_int_type.mk_word p u ≠ option_int_type.mk_word p v) {a : mono_data r}
    (ha : all_satisfy_predicate 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : option_int_type) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (def_height_bounds_and_constructions_3 S U lam ι r u) (def_height_bounds_and_constructions_3 S U lam ι r v) (cone_family_by_option_int S 1 a (index_split ι r) w) := by
  have base_result_concludes_main_package := cone_separation_property_cone_separation_and_measure S (ι := ι) (r := r) hW hUo hUI h_theta_param_2 huv
  rw [base_result_concludes_main_package.step_partition_characterization]
  have h1 := pairing_nonnegativity_and_independence.nonneg_with S (ι := ι) hW hUo hUI h_theta_param_2 ha haU w u
  have h2 := pairing_nonnegativity_and_independence.nonneg_with S (ι := ι) hW hUo hUI h_theta_param_2 ha haU w v
  have h3 := base_result_concludes_main_package.determinant_increases_distance (cone_family_by_option_int S 1 a (index_split ι r) w)
  linarith

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
