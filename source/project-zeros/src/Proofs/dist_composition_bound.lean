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

theorem dist_composition_bound {n : X} (hn : n ∈ S.term_index_type) {y z : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y) (hz : is_zero_element z)
    (hzb : is_regular_point z) :
    dist (S.R n (y ⊞₂ z)) (S.R (S.R n z) y) ^ 2 ≤ 2 * S.negative_inner_sum n y z := by
  set s := y ⊞₂ z with h_s_def
  have eval2_homogeneous_scaling_compatible_embedding_lifting : is_zero_element s := by
    have h1 := normed_smul_metric_space.additive_pairing (step_function_structure_entropy_decomposition_determinant.const (1 : ℝ) : step_function_structure_entropy_decomposition_determinant 𝔏) y z
    have h2 := normed_smul_metric_space.additive_pairing (step_function_structure_entropy_decomposition_determinant.const (-1 : ℝ) : step_function_structure_entropy_decomposition_determinant 𝔏) y z
    simp only [step_function_structure_entropy_decomposition_determinant.pairing_const_left] at h1 h2
    unfold is_zero_element at hy hz ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hzb
  have hnz : S.R n z ∈ S.term_index_type := S.cartan_closure n hn z hz a ha
  have hm : S.R n s ∈ S.Z := S.mem_z n hn s eval2_homogeneous_scaling_compatible_embedding_lifting
  have hcmp := S.cmp (S.R n z) hnz (S.R n s) hm y hy
  have h_matrix_eq := S.retraction_lipschitz_2 n hn s z eval2_homogeneous_scaling_compatible_embedding_lifting hz
  have log_height_upper_bound_height_bounds_and_monotonicity : dist s z = norm_from_origin y := by
    rw [h_s_def, normed_smul_metric_space.op_commutativity, dist_comm]
    exact normed_smul_metric_space.dist_op_right z y
  have unique_derivation_implies_homogeneous_irreducibility : dist y s = norm_from_origin z := by
    rw [h_s_def]
    exact normed_smul_metric_space.dist_op_right y z
  have h_ceil_bound_13 := S.inner_product_bound_3 n hn y s hy eval2_homogeneous_scaling_compatible_embedding_lifting
  have hsq := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure y s
  have hnb : norm_from_origin s ^ 2 = norm_from_origin y ^ 2 + norm_from_origin z ^ 2 + 2 * inner_product_form y z := normed_smul_metric_space.norm_sq_expansion y z
  have h_rank_sum_ge_two : dist (S.R n s) (S.R n z) ^ 2 ≤ norm_from_origin y ^ 2 := by
    rw [← log_height_upper_bound_height_bounds_and_monotonicity]
    gcongr
  rw [unique_derivation_implies_homogeneous_irreducibility] at hsq
  unfold negative_inner_sum defect_term
  linarith

end retraction_structure

end spectral_character_approximation.matroid_extension
