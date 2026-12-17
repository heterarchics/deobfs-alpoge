module
public import Proofs.evaluation_subspace_matrix
public import Proofs.step_function_measure

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.measure_step_function

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem cardinality_difference_bound_measure_step_function {k : ℕ} (z : Fin k → h.W.M.F) (b : ℕ) :
    (finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h (apply_scalar_to_family h z (2 * b)) (2 * b)) -
        finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h (apply_scalar_to_family h z (2 * b)) (2 * b) ⊓ evaluation_subspace h (apply_scalar_to_family h z b) (2 * b))) +
      (finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h (apply_scalar_to_family h z b) (2 * b)) -
        finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h (apply_scalar_to_family h z (2 * b)) (2 * b) ⊓ evaluation_subspace h (apply_scalar_to_family h z b) (2 * b))) ≤
      ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
        (finite_strict_complete_distance.is_pow_of_succ ((z v).step (a : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step (1 - (a : ℝ)))) := by
  apply le_of_eq
  rw [show evaluation_subspace h (apply_scalar_to_family h z (2 * b)) (2 * b) ⊓ evaluation_subspace h (apply_scalar_to_family h z b) (2 * b) =
      matrix_step_filtration_foundations.singletons_iInf (fun p : Fin k × Fin (2 * (2 * b)) =>
        ((z p.1).is_rat_trunc ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ⊓
          ((z p.1).is_rat_trunc (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))) from matrix_step_filtration_foundations.pi_map_inf _ _]
  simp only [evaluation_subspace, apply_scalar_to_family, matrix_step_filtration_foundations.card_pi_unit_eq_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => sum_step_function_reindex h (z v) b

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.measure_step_function
