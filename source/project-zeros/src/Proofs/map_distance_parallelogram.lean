module

public import Proofs.operator_norm_and_concentration
public import Proofs.normed_cone_structure
public import Proofs.inner_product_boxplus_ops

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}

theorem map_distance_nonincreasing (S : dense_embedding_data h c p) (x y : h.W.M.F) : inner_product_form x y ≤ inner_product_form (S.residual_map x) (S.residual_map y) := by
  have hd := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive S x y
  have h0 : 0 ≤ dist (S.residual_map x) (S.residual_map y) := dist_nonneg
  have hsq : dist (S.residual_map x) (S.residual_map y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h0 hd 2
  simp only [inner_product_form, spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm S x, spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm S y]
  linarith

theorem parallelogram_inequality_approximation_bounds_and_height_estimates (S : dense_embedding_data h c p) (u v : h.W.M.F) :
    norm_from_origin u ^ 2 + inner_product_form u v ≤ inner_product_form (S.residual_map (u ⊞₂ v)) (S.residual_map u) := by
  have h1 := map_distance_nonincreasing S (u ⊞₂ v) u
  rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_symm_normed_cone_structure (u ⊞₂ v) u, entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_op_left] at h1
  exact h1

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates

end
