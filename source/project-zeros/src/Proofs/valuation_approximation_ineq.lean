module

public import Proofs.height_function_structure
public import Proofs.field_isometry_condition
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.prime_element_transform

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data.valuation_triangle_inequality
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}
  (S : dense_embedding_data h c p)

theorem val_approx_triangle_ineq {u u' u'' α β β' : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u')
    (hu'' : field_galois_approximation.field_surj_onto h u'') (sum_eq_zero_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') (orth_pair_u_u'' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u'') (hα : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' α)
    (hβ' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' β') (hβ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    inner_product_form (S.residual_map α) (S.residual_map β) ≤ inner_product_form (S.residual_map α) (S.residual_map β') + norm_from_origin α * o := by
  obtain ⟨-, -, hb⟩ := prime_element_transform_preservation.map_preserves_kernel_and_addition S hu hu'' orth_pair_u_u'' hβ
  obtain ⟨h_pow_mul_bound, -, hb'⟩ := prime_element_transform_preservation.map_preserves_kernel_and_addition S hu hu' sum_eq_zero_2 hβ'
  obtain ⟨hka, -, -⟩ := prime_element_transform_preservation.map_preserves_kernel_and_addition S hu hu' sum_eq_zero_2 hα
  have hr' := prime_element_transform_preservation.map_preserves_pairing_lattice_pairing_reduction S hu hu' sum_eq_zero_2
  have hd' : dist (S.residual_map (β ⊞₂ u)) (S.residual_map (β' ⊞₂ u)) ≤ o := (reduction_data_field_valuation_galois.dist_nonexpanding_under S.res _ _).trans hd
  rw [hb, hb'] at hd'
  have h1 : inner_product_form (S.residual_map β ⊞₂ S.residual_map u) (S.residual_map α) - inner_product_form (S.residual_map β' ⊞₂ S.residual_map u) (S.residual_map α) ≤
      dist (S.residual_map β ⊞₂ S.residual_map u) (S.residual_map β' ⊞₂ S.residual_map u) * norm_from_origin (S.residual_map α) :=
    additive_combinatorics_sieve.inner_lipschitz_in_second_arg (S.residual_map β ⊞₂ S.residual_map u) (S.residual_map β' ⊞₂ S.residual_map u) (S.residual_map α)
  have hn : norm_from_origin (S.residual_map α) = norm_from_origin α := (reduction_data_field_valuation_galois.restriction_preserves_invariants S.res α).2
  have h2 : inner_product_form (S.residual_map α) (S.residual_map β' ⊞₂ S.residual_map u) = inner_product_form (S.residual_map α) (S.residual_map β') + inner_product_form (S.residual_map α) (S.residual_map u) :=
    hr'.additive_pairing h_pow_mul_bound hka
  have h3 : inner_product_form (S.residual_map α) (S.residual_map β) + inner_product_form (S.residual_map α) (S.residual_map u) ≤ inner_product_form (S.residual_map α) (S.residual_map β ⊞₂ S.residual_map u) :=
    normed_smul_metric_space.additive_pairing (S.residual_map α) (S.residual_map β) (S.residual_map u)
  have h4 : dist (S.residual_map β ⊞₂ S.residual_map u) (S.residual_map β' ⊞₂ S.residual_map u) * norm_from_origin α ≤ o * norm_from_origin α :=
    mul_le_mul_of_nonneg_right hd' (norm_nonneg_normed_cone_structure_3 α)
  rw [inner_symm_normed_cone_structure (S.residual_map β ⊞₂ S.residual_map u), inner_symm_normed_cone_structure (S.residual_map β' ⊞₂ S.residual_map u), hn] at h1
  linarith

end spectral_character_approximation.dense_embedding_data.valuation_triangle_inequality
