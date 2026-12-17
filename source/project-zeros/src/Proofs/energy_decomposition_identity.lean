module

public import Proofs.shear_matrix_node_polynomials
import Proofs.joint_measure_shifts
import Proofs.step_projection_volume
import Proofs.lattice_discriminant_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem energy_decomposition_identity {p : ℚ × ℚ} (hp : p ≠ 0) :
    F.main_quantity = (1 - 1 / (k : ℝ)) * ∑ v, inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) -
      (1 - 1 / (2 * k : ℝ)) * norm_from_origin ((F.E.mk_step_function_data.support_pair p).translate_step F.E.total_rank_sum) ^ 2 + 1 / 2 * ∑ v, norm_from_origin (F.node_field_element v) ^ 2 := by
  have hk : (k : ℝ) ≠ 0 := by
    have := F.two_le
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have h_matrix_eq : (F.E.total_rank_sum : ℝ) = k * F.pair_relation_def := by
    have h : F.E.total_rank_sum = ∑ v, F.E.R v := rfl
    rw [h]
    simp [F.r_formula_explicit_invariants]
  have alg_hom_result : ∀ v, (F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).step_mean = ∑ v, (F.E.z v).step_mean :=
    fun v => F.E.equals_sum (by simp)
  have hmp : (F.E.mk_step_function_data.support_pair p).step_mean = ∑ v, (F.E.z v).step_mean := F.E.equals_sum hp
  have h_red : ∀ (x : A.M.F) (c : ℝ),
      norm_from_origin (x.translate_step c) ^ 2 = norm_from_origin x ^ 2 + 2 * c * x.step_mean + c ^ 2 * entropy_decomposition_determinant.top_val (A.M.Sub Unit) := by
    intro x c
    rw [← norm_sq_eq_sq_norm, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, norm_sq_eq_sq_norm]
    ring
  have h_cofinite_limit_eq : F.E.mk_step_function_data.cofinite_limit_distance F.E.mk_step_function_data = norm_from_origin (F.E.mk_step_function_data.support_pair p) ^ 2 := matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square _ hp
  have h1 : ∑ v, inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) =
      ∑ v, inner_product_form (F.E.z v) (F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)) + (F.E.total_rank_sum : ℝ) * ∑ v, (F.E.z v).step_mean +
        k * (F.pair_relation_def * (∑ v, (F.E.z v).step_mean + F.E.total_rank_sum * entropy_decomposition_determinant.top_val (A.M.Sub Unit))) := by
    simp only [node_field_element, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, alg_hom_result,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : ∑ v, norm_from_origin (F.node_field_element v) ^ 2 = ∑ v, norm_from_origin (F.E.z v) ^ 2 + 2 * F.pair_relation_def * ∑ v, (F.E.z v).step_mean +
      k * ((F.pair_relation_def : ℝ) ^ 2 * entropy_decomposition_determinant.top_val (A.M.Sub Unit)) := by
    simp only [node_field_element, h_red, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 := h_red (F.E.mk_step_function_data.support_pair p) F.E.total_rank_sum
  rw [hmp] at h3
  rw [h1, h2, h3, main_quantity, h_cofinite_limit_eq, h_matrix_eq]
  field_simp
  ring

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
