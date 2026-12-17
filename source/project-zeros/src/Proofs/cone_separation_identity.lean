module
public import Proofs.measure_convolution_construction
public import Proofs.cone_sequence_construction
public import Proofs.finite_product_relation
public import Proofs.cone_eval_mod_p
public import Proofs.matrix_finsupp_linear_map

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem reverse_symmetry_identity (γ : ℝ → ℝ≥0) : decreasing_scalar_cone_sequence r 1 γ + decreasing_scalar_cone_sequence r 1 γ ∘ Fin.rev = constant_scalar_cone_sequence r 1 γ := by
  funext i j μ
  have hi := i.isLt
  simp only [decreasing_scalar_cone_sequence, constant_scalar_cone_sequence, Pi.add_apply, Function.comp_apply, Pi.smul_apply, Fin.val_rev]
  rw [← add_nsmul]
  congr 1
  omega

theorem cone_separation_property_cone_separation_and_measure (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {u v : option_int_type} (huv : option_int_type.mk_word p u ≠ option_int_type.mk_word p v) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (def_height_bounds_and_constructions_3 S U lam ι r u) (def_height_bounds_and_constructions_3 S U lam ι r v) := by
  have base_result_concludes_main_package : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) :=
    (S.triple_property_of_approximation h_theta_param_2 0 (r + 1)).1
  have threshold_k := open_set_relation_iteration S (r := r) (ι := ι) hW hUo hUI h_theta_param_2 u
  have beta_r_times_V_b1_eq_M1_c_minus_a := open_set_relation_iteration S (r := r) (ι := ι) hW hUo hUI h_theta_param_2 v
  have hsum : cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v ⊞₂ cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) u =
      (r : ℝ≥0) • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
    obtain ⟨C, hC, e⟩ := spectral_character_approximation.cone_evaluation_bounds.sum_cone_evals_via_matrix S (open_subset_x hW hUo hUI) (open_subset_x hW hUo hUI)
      construction_cone_separation_and_measure_3.1 construction_cone_separation_and_measure_3.1 construction_cone_separation_and_measure_2 huv
    rw [e, reverse_symmetry_identity]
    exact matrix_linear_map_equivalence.cone_integral_matrix_transform S hW hUo hUI h_theta_param_2 hC
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair def_height_bounds_and_constructions_3
  set N := S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1) with hN
  set Z := S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) with one_point_weighted_sum_probabilistic_independence_bounds
  set A := cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) u with hA
  set B := cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v with hB
  set t : ℝ≥0 := (r : ℝ≥0) / 2 with ht
  have h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (t • N) (t • Z) := base_result_concludes_main_package.symm.smul t
  have h_relation_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • N) (t • Z) A := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_pair base_result_concludes_main_package.symm threshold_k t
  have sheaf_morphism : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • N) (t • Z) B := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_pair base_result_concludes_main_package.symm beta_r_times_V_b1_eq_M1_c_minus_a t
  have pair_four_eq_neg : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • N) (t • Z) (t • N) := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_point_n h'
  calc A ⊞₂ t • N ⊞₂ (B ⊞₂ t • N) = A ⊞₂ t • N ⊞₂ B ⊞₂ t • N :=
        (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.indep_add_assoc h' (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.between_add_closed h' h_relation_2 pair_four_eq_neg) sheaf_morphism).symm
    _ = B ⊞₂ A ⊞₂ t • N ⊞₂ t • N := by
        rw [normed_smul_metric_space.op_commutativity (A ⊞₂ t • N) B, ← step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.indep_add_assoc h' sheaf_morphism h_relation_2]
    _ = B ⊞₂ A ⊞₂ (t • N ⊞₂ t • N) := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.indep_add_assoc h' (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.between_add_closed h' sheaf_morphism h_relation_2) pair_four_eq_neg
    _ = (r : ℝ≥0) • Z ⊞₂ (r : ℝ≥0) • N := by
        rw [hsum, normed_smul_metric_space.op_smul_add, ht, add_halves]
    _ = 0 := by
        rw [← normed_smul_metric_space.smul_dist_add, show Z ⊞₂ N = 0 from base_result_concludes_main_package, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
