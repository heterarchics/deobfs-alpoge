module

public import Proofs.diophantine_approx_matrices
public import Proofs.convex_cone_partial_sums
public import Proofs.kernel_equivariance_local
public import Proofs.step_function_transforms
public import Proofs.one_point_embedding_data
public import Proofs.move_group_energy_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.binomial_matrix_interpolation_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem scalar_commutes_with_construction {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) (R : ℕ) (x : Fin k → A.M.F)
    (g : equiv_relabeling_as_monodromy_matrix) (p : ℚ × ℚ) :
    g • ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (x v)) R fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _).mk_step_function_data.support_pair p).is_rat_of =
      ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (g • x v)) R fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _).mk_step_function_data.support_pair p).is_rat_of := by
  have hz : ∀ v, (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (g • x v)) R fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _).z v =
      finite_strict_complete_distance.lift_filter_from_submodule (A.act.hom g) (A.log_bound_invariant g Unit)
        ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (x v)) R fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _).z v) := fun v => by
    show matrix_step_filtration_foundations.trunc_id_of_bounded R (g • x v) = finite_strict_complete_distance.lift_filter_from_submodule (A.act.hom g) (A.log_bound_invariant g Unit) (matrix_step_filtration_foundations.trunc_id_of_bounded R (x v))
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    exact (embedding_weighted_sum_approximation.truncation_commutes_with_hom (A.act.hom g) (A.log_bound_invariant g Unit) R (x v)).symm
  rw [matrix_step_filtration_foundations.eval_map_under_hom (A.act.hom g) (A.log_bound_invariant g Unit)
    (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (x v)) R fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _)
    (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (g • x v)) R fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _) rfl hz p,
    admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← partition_degree_bounds.commutes_with_action_energy_approximation_bounds]
  rfl

end spectral_character_approximation.matrix_word_data.binomial_matrix_interpolation_properties
