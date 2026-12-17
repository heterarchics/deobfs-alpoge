module
public import Proofs.submodule_step_truncation
public import Proofs.step_submodule_structure
import Proofs.resultant_ring_map
import Proofs.trunc_coeff_matrix

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem sub_step_decreases_exponent (E : h.matrix_family_structure k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : L}
    (kernel_nonzero : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.bidiagonal_matrix α β e) (sub_step E v a (e + 1)) = sub_step E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have g_inverse_lipschitz : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [g_inverse_lipschitz]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm kernel_nonzero))
  show matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.left_J_negation (E.g v) (e + 1)) (step_sub_from_integer (E.z v) a (e + 1))) =
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.left_J_negation (E.g v) e) (step_sub_from_integer (E.z v) a e)
  rw [matrix_scale_commute hg, scale_identity _ _ _ _ hb]

open Polynomial in
theorem sub_step_polynomial_exponent (E : h.matrix_family_structure k) (v : Fin k) (boolean_component_weight : E.g v 0 1 ≠ 0) (a : ℤ) (i : ℕ) :
    ∀ m e : ℕ, m + i = e →
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : L[X]) m e) (sub_step E v a e) = sub_step E v a m := by
  induction i with
  | zero =>
    intro m e mem_map_witness
    subst mem_map_witness
    simp [matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_one_diag_eq_one]
  | succ i ih =>
    intro m e mem_map_witness
    subst mem_map_witness
    have hp : (X : L[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product (X ^ i) hp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X : L[X]) m (m + 1) = matrix_step_filtration_foundations.bidiagonal_matrix (1 : L) 0 m := by
      rw [matrix_step_filtration_foundations.linear_poly_trunc_eq]; simp
    rw [hl]
    exact sub_step_decreases_exponent E v a m (by simpa using boolean_component_weight)

open Polynomial in
theorem shift_decrement_index (E : h.matrix_family_structure k) (h₀ : E.bounded_prime_predicate (0, 1)) (s : Fin k → ℕ) (n : ℤ) {e i : ℕ} (hi : i ≤ e) :
    sub_truncate h i (sub_infimum E s n e) = sub_infimum E s n (e - i) := by
  have hc : (toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : (𝓞 L)[X]) (e - i) e) : Matrix (Fin e) (Fin (e - i)) L) =
      matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : L[X]) (e - i) e := by
    change (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : (𝓞 L)[X]) (e - i) e).map (algebraMap (𝓞 L) L) = _
    rw [matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map]
    simp
  unfold sub_truncate sub_infimum
  rw [hc, finite_strict_complete_distance.comap_inf_commutes]
  refine iInf_congr fun v => ?_
  have boolean_component_weight : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations] using this
  exact sub_step_polynomial_exponent E v boolean_component_weight _ i (e - i) e (Nat.sub_add_cancel hi)

end submodule_step_entropy_bounds
end additive_combinatorics_sieve.Field
