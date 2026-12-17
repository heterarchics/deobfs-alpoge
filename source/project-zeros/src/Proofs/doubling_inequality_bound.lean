module
public import Proofs.evaluation_subspace_matrix
public import Proofs.house_bound_entropy
public import Proofs.evaluation_subspace_coloring
public import Proofs.step_function_bounds_3
public import Proofs.cardinality_difference_bound
public import Proofs.subspace_sup_rank

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem doubling_inequality (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.matrix_family_structure k), E.H ≤ H → E.twisted_all_steps_in_complement (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.finite_step_range_condition (z v)) → (∀ v, ∃ R : ℕ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) → ∀ b : ℕ, 1 ≤ b →
      subspace_measure_difference h E (apply_scalar_to_family h z b) b - C * b * ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
          (finite_strict_complete_distance.is_pow_of_succ ((z v).step (a : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step (1 - (a : ℝ)))) - C * b * Real.log (4 * b) ≤
        subspace_measure_difference h E (apply_scalar_to_family h z (2 * b)) (2 * b) := by
  obtain ⟨C, valuation_compat_3, hC⟩ := lower_bound_with_correction h k H
  refine ⟨2 * C, by positivity, ?_⟩
  intro E morphism_point hoff z hf hint b hb
  have hfu : ∀ v, h.finite_step_range_condition (apply_scalar_to_family h z b v) := fun v => measure_step_function.operation_preserves_property_measure_step_function h (z v) (hf v) _
  have hfz : ∀ v, h.finite_step_range_condition (apply_scalar_to_family h z (2 * b) v) := fun v => measure_step_function.operation_preserves_property_measure_step_function h (z v) (hf v) _
  have hwu : h.W.sub_module_closure_inductive (evaluation_subspace h (apply_scalar_to_family h z b) (2 * b)) :=
    supremum_rank_additivity.of_pi_x h.toExt _ fun p => (hfu p.1).2 _
  have hwz : h.W.sub_module_closure_inductive (evaluation_subspace h (apply_scalar_to_family h z (2 * b)) (2 * b)) :=
    supremum_rank_additivity.of_pi_x h.toExt _ fun p => (hfz p.1).2 _
  have reduce_polynomial_identity_to_S := hC E morphism_point hoff (2 * b) (by omega) (apply_scalar_to_family h z (2 * b)) (apply_scalar_to_family h z b) hwz hwu
  have hrange := doubling_idempotent h E hoff (apply_scalar_to_family h z b) b
    (fun v => by obtain ⟨R, hR⟩ := hint v; exact measure_step_function.step_preserves_bounded h (z v) hR b) hfu
  have hlen := measure_step_function.cardinality_difference_bound_measure_step_function h z b
  rw [hrange] at reduce_polynomial_identity_to_S
  push_cast at reduce_polynomial_identity_to_S
  have nonvanishing_log_representation : Real.log (2 * (2 * (b : ℝ))) = Real.log (4 * b) := by ring_nf
  rw [nonvanishing_log_representation] at reduce_polynomial_identity_to_S
  have corollary_Q : (0 : ℝ) ≤ b := by positivity
  have hm := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ C * (2 * b))
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
