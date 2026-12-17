module

public import Proofs.height_function_structure
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dense_embedding_data.bilinear_form_difference_bound_spectral_character_approximation {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data h c p) {F z p₂ y₂ : h.W.M.F}
    (t ρ : ℝ≥0) (hρ : 0 < ρ) (hF : F.step_mean = 0) (hz : z.step_mean = 0) (hp₂ : p₂.step_mean = 0) (hy₂ : y₂.step_mean = 0) :
    S.b p₂ (S.base_point (t • F)) - S.b y₂ (S.base_point (t • F)) ≤
      t * (inner_product_form z F + norm_from_origin z ^ 2 / (2 * ρ)) + t * norm_from_origin F * (dist p₂ (z ⊞₂ ρ • F) + dist y₂ (ρ • F)) := by
  have hn : S.lub_value (S.base_point (t • F)) = 0 := (S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (t • F) (t • F)).2.1
  have htF : (t • F).step_mean = 0 := by rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hF, mul_zero]
  have h_rho_map : (ρ • F).step_mean = 0 := by rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hF, mul_zero]
  have h_factorization_2 : (z ⊞₂ ρ • F).step_mean = 0 := by rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hz, h_rho_map, add_zero]
  have hdn : dist (S.base_point (t • F)) filtration_data_field_galois_approximation.o = t * norm_from_origin F := by
    have h0 := S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm (t • F)
    rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve htF, norm_smul_nnreal] at h0
    exact h0
  have e1 : |S.b p₂ (S.base_point (t • F)) - S.b (z ⊞₂ ρ • F) (S.base_point (t • F))| ≤
      dist p₂ (z ⊞₂ ρ • F) * (t * norm_from_origin F) := by
    rw [← hdn]; exact additive_combinatorics_sieve.b_lipschitz_in_y_additive_combinatorics_sieve S.pair_equiv_fin_mul hp₂ h_factorization_2 hn
  have e2 : |S.b y₂ (S.base_point (t • F)) - S.b (ρ • F) (S.base_point (t • F))| ≤ dist y₂ (ρ • F) * (t * norm_from_origin F) := by
    rw [← hdn]; exact additive_combinatorics_sieve.b_lipschitz_in_y_additive_combinatorics_sieve S.pair_equiv_fin_mul hy₂ h_rho_map hn
  have eval_rename_sum_inr_eq_aeval_map : S.b (z ⊞₂ ρ • F) (S.base_point (t • F)) ≤ norm_from_origin (z ⊞₂ ρ • F) * (t * norm_from_origin F) := by
    have h0 := S.pair_equiv_fin_mul.bilinear_form_bounded_by_norm_times_distance (z ⊞₂ ρ • F) (S.base_point (t • F))
    rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_factorization_2] at h0
    rw [← hdn]
    exact (le_abs_self _).trans h0
  have bounded_rational_projection_from_linear_map : (ρ : ℝ) * (t * norm_from_origin F ^ 2) ≤ S.b (ρ • F) (S.base_point (t • F)) := by
    have h0 := (S.pair_equiv_fin_mul.inner_product_and_distance_inequality (ρ • F) (t • F)).1
    rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_rho_map, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve htF, inner_smul_left_nnreal, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm] at h0
    exact h0
  have bounded_height_and_index_main_implication : norm_from_origin (z ⊞₂ ρ • F) ^ 2 = norm_from_origin z ^ 2 + (ρ : ℝ) ^ 2 * norm_from_origin F ^ 2 + 2 * ρ * inner_product_form z F := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure]
    ring
  have h_one_le_rho_2 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have nonzero_weight_existence_main_implication_chains_2 : norm_from_origin F * norm_from_origin (z ⊞₂ ρ • F) ≤ ρ * norm_from_origin F ^ 2 + inner_product_form z F + norm_from_origin z ^ 2 / (2 * ρ) := by
    have hsq := sq_nonneg ((ρ : ℝ) * norm_from_origin F - norm_from_origin (z ⊞₂ ρ • F))
    have hr : (ρ : ℝ) * (ρ * norm_from_origin F ^ 2 + inner_product_form z F + norm_from_origin z ^ 2 / (2 * ρ)) =
        ρ ^ 2 * norm_from_origin F ^ 2 + ρ * inner_product_form z F + norm_from_origin z ^ 2 / 2 := by
      field_simp
    have key : (ρ : ℝ) * (norm_from_origin F * norm_from_origin (z ⊞₂ ρ • F)) ≤
        (ρ : ℝ) * (ρ * norm_from_origin F ^ 2 + inner_product_form z F + norm_from_origin z ^ 2 / (2 * ρ)) := by
      rw [hr]
      nlinarith [hsq, bounded_height_and_index_main_implication]
    exact le_of_mul_le_mul_left key h_one_le_rho_2
  have h_weight := mul_le_mul_of_nonneg_left nonzero_weight_existence_main_implication_chains_2 t.2
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, h_weight]

end spectral_character_approximation
