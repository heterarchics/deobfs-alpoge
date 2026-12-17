module

public import Proofs.sub_shift_iterate_bound
public import Proofs.submodule_shift_polynomial
import Proofs.resultant_ring_map
import Proofs.trunc_coeff_matrix

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

open Polynomial in
theorem sub_result_truncation_identity {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (v : Fin k) (boolean_component_weight : E.g v 0 1 ≠ 0)
    (a : ℤ) (i : ℕ) : ∀ m e : ℕ, m + i = e →
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : ℚ[X]) m e) (sub_step E v a e) = sub_step E v a m := by
  induction i with
  | zero =>
    intro m e h
    subst h
    simp [matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_one_diag_eq_one]
  | succ i ih =>
    intro m e h
    subst h
    have hp : (X : ℚ[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product (X ^ i) hp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : ℚ[X]) m (m + 1) = matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℚ) 0 m := by
      rw [matrix_step_filtration_foundations.linear_poly_trunc_eq]; simp
    rw [hl]
    exact sub_shift_eq_of_nonzero_coeff E v a m (by simpa using boolean_component_weight)

open Polynomial in
theorem shift_decrement_index {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.bounded_prime_predicate (0, 1)) (s : Fin k → ℕ) (n : ℤ)
    {e i : ℕ} (hi : i ≤ e) : sub_truncate i (sub_infimum E s n e) = sub_infimum E s n (e - i) := by
  have hc : matrix_map_int_to_ring ℚ (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : ℤ[X]) (e - i) e) = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : ℚ[X]) (e - i) e := by
    change (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : ℤ[X]) (e - i) e).map (Int.castRingHom ℚ) = _
    rw [matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map]
    simp
  unfold sub_truncate sub_infimum
  rw [hc, finite_strict_complete_distance.comap_inf_commutes]
  refine iInf_congr fun v => ?_
  have boolean_component_weight : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations] using this
  exact sub_result_truncation_identity E v boolean_component_weight _ i (e - i) e (Nat.sub_add_cancel hi)

end additive_combinatorics_sieve
