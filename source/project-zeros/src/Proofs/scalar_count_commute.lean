module

public import Proofs.approximation_transfer_2
import Proofs.step_function_transforms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.scalar_count_commute

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem scalar_action_commutes_with_count {k : ℕ} (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) (g : equiv_relabeling_as_monodromy_matrix)
    (y : Fin k → w.A.M.F) (R : ℕ) (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) (hgy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y v) R)
    {p : ℚ × ℚ} (hp : p ≠ 0) :
    (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => g • y v) R hgy).mk_step_function_data.support_pair p = g • (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hy).mk_step_function_data.support_pair p := by
  exact matrix_step_filtration_foundations.eval_map_under_hom (w.A.act.hom g) (w.A.log_bound_invariant g Unit) (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hy)
    (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun v => g • y v) R hgy) rfl (fun v => rfl) p

end spectral_character_approximation.scalar_count_commute
