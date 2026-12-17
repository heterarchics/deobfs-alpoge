module
public import Proofs.sieve_hypothesis_bundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem bilinear_form_distance_bound_main_variance_and_approximation_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (a b s p : w.A.M.F) {δ ε : ℝ}
    (hd : dist (a ⊞₂ p) (b ⊞₂ p) ≤ δ) (he : dist (a ⊞₂ s) (a ⊞₂ b) ≤ ε)
    (h1 : inner_product_form (a ⊞₂ p) (a ⊞₂ s) = norm_from_origin a ^ 2 + inner_product_form p s) (h2 : inner_product_form (a ⊞₂ p) a = norm_from_origin a ^ 2)
    (h3 : inner_product_form (b ⊞₂ p) b = norm_from_origin b ^ 2) (hab : norm_from_origin b = norm_from_origin a) :
    norm_from_origin a ^ 2 - norm_from_origin a * δ - norm_from_origin (a ⊞₂ p) * ε ≤ inner_product_form p s := by
  have i_two_ge_one := additive_pairing (a ⊞₂ p) a b
  have alpha_plus_three_le_two_pow_i_two := cross_inner_product_approx b (a ⊞₂ p) (b ⊞₂ p)
  have index_type_d_lower_bound_one := cross_inner_product_approx (a ⊞₂ p) (a ⊞₂ s) (a ⊞₂ b)
  rw [inner_symm_normed_cone_structure b (a ⊞₂ p), inner_symm_normed_cone_structure b (b ⊞₂ p), h3, hab] at alpha_plus_three_le_two_pow_i_two
  have corollary_Q := norm_nonneg_normed_cone_structure_3 a
  have hδ : norm_from_origin a * dist (a ⊞₂ p) (b ⊞₂ p) ≤ norm_from_origin a * δ := mul_le_mul_of_nonneg_left hd corollary_Q
  have hε : norm_from_origin (a ⊞₂ p) * dist (a ⊞₂ s) (a ⊞₂ b) ≤ norm_from_origin (a ⊞₂ p) * ε :=
    mul_le_mul_of_nonneg_left he (norm_nonneg_normed_cone_structure_3 _)
  have a2 := abs_le.1 alpha_plus_three_le_two_pow_i_two
  have a3 := abs_le.1 index_type_d_lower_bound_one
  rw [h1] at a3
  linarith [a2.1, a2.2, a3.1, a3.2]

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds
