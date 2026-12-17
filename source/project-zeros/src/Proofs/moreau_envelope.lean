module

public import Proofs.retraction_busemann_gap

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
open scoped NNReal

variable {𝔏 : Type*} [valued_complete_lattice 𝔏] {X : Type*} [MetricSpace X]

namespace retraction_structure

variable (S : retraction_structure 𝔏 X)

theorem moreau_envelope_inequality {n : X} (hn : n ∈ S.term_index_type) {y z : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y) (hz : is_zero_element z)
    (hzb : is_regular_point z) {m : X} (hm : m ∈ S.Z) {t : ℝ≥0} (ht : 0 < t) :
    S.defect_term n y m + S.defect_term n z m - dist n m ^ 2 / (2 * t) - S.negative_inner_sum n y (t • z) ≤
      S.defect_term n (y ⊞₂ z) m := by
  have log_bound_32 : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : is_zero_element (y ⊞₂ z) := by
    unfold is_zero_element at *
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy, hz, add_zero]
  have h_height_pair_u_one : is_zero_element (t • z) := scalar_mul_preserves_regular hz t
  have h_squared_norm_mul : n ∈ S.Z := S.cartan_matrix_subset hn
  have prime_int_p : S.R n (t • z) ∈ S.Z := S.mem_z n hn _ h_height_pair_u_one
  have h2 := S.inner_product_bound_3 n hn (y ⊞₂ z) (t • z) hs h_height_pair_u_one
  rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure] at h2
  have h3 := S.cmp n hn m hm (t • z) h_height_pair_u_one
  rw [S.b_scales_linearly m hm t z hz, S.b_scales_linearly n h_squared_norm_mul t z hz, normed_smul_metric_space.norm_smul_nnreal, dist_comm m n] at h3
  have h4 := S.b_lipschitz m hm (S.R n (t • z)) prime_int_p y (y ⊞₂ z) hy hs
  rw [normed_smul_metric_space.dist_op_right] at h4
  have h_a4_ne_zero := le_trans (le_abs_self _) h4
  have reduction_coordinate_height_dichotomy : inner_product_form (y ⊞₂ z) z = norm_from_origin z ^ 2 + inner_product_form y z := by
    have e1 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure z (y ⊞₂ z)
    have e2 : dist z (y ⊞₂ z) = norm_from_origin y := by
      rw [normed_smul_metric_space.op_commutativity]
      exact normed_smul_metric_space.dist_op_right z y
    have eval_rename_sum_inr_eq_aeval_map := normed_smul_metric_space.norm_sq_expansion y z
    rw [e2] at e1
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (y ⊞₂ z) z]
    linarith
  set D := dist m (S.R n (t • z)) with hD
  have h_extra_21 : norm_from_origin z * D ≤ D ^ 2 / (2 * t) + t * norm_from_origin z ^ 2 / 2 := by
    have e : D ^ 2 / (2 * t) + t * norm_from_origin z ^ 2 / 2 - norm_from_origin z * D = (D - t * norm_from_origin z) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (D - t * norm_from_origin z) ^ 2 / (2 * t) := by positivity
    linarith
  have hA : S.b z m - S.b z n ≤ dist n m ^ 2 / (2 * t) + t * norm_from_origin z ^ 2 / 2 - D ^ 2 / (2 * t) := by
    have key : 2 * t * (S.b z m - S.b z n) ≤ dist n m ^ 2 + t ^ 2 * norm_from_origin z ^ 2 - D ^ 2 := by
      nlinarith [h3]
    have e : dist n m ^ 2 / (2 * t) + t * norm_from_origin z ^ 2 / 2 - D ^ 2 / (2 * t) =
        (dist n m ^ 2 + t ^ 2 * norm_from_origin z ^ 2 - D ^ 2) / (2 * t) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h_val_ineq : (t : ℝ) * inner_product_form (y ⊞₂ z) z = t * norm_from_origin z ^ 2 + t * inner_product_form y z := by
    rw [reduction_coordinate_height_dichotomy]
    ring
  unfold defect_term negative_inner_sum defect_term
  rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure]
  linarith

end retraction_structure

end spectral_character_approximation.matroid_extension
