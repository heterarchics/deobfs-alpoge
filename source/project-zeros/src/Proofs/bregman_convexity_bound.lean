module

public import Proofs.bilinear_form_lipschitz_bounds
import Proofs.projection_nonexpansive

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem convexity_inequality_bregman_additive_combinatorics_sieve {y x x' : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hx : x.step_mean = 0) (hx' : x'.step_mean = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.base_point x) + t * v.b y (v.base_point x') - norm_from_origin y * √((negative_inner_sum v x' x + negative_inner_sum v x x') / 2) ≤
      v.b y (v.base_point (convex_comb_preserved x x' t)) := by
  have hvol : ∀ z : step_function_structure_entropy_decomposition_determinant 𝔏, v.lub_value (v.base_point z) = 0 := fun z => (v.g_lipschitz_and_bilinear_bound z z).2.1
  have hmem : ∀ z : step_function_structure_entropy_decomposition_determinant 𝔏, v.base_point z ∈ {n ∈ v.B | v.lub_value n = 0} := fun z => ⟨v.g_maps_into_B z, hvol z⟩
  have hp0 : v.lub_value (convex_comb_preserved (v.base_point x) (v.base_point x') t) = 0 :=
    (v.level_set_zero_is_nonempty.convex _ (hmem x) _ (hmem x') t ht).2
  have h_product_result : (1 - t) * v.b y (v.base_point x) + t * v.b y (v.base_point x') ≤ v.b y (convex_comb_preserved (v.base_point x) (v.base_point x') t) :=
    v.b_satisfies_property y _ _ t ht
  have hlip := b_lipschitz_in_n_additive_combinatorics_sieve v hy (hvol (convex_comb_preserved x x' t)) hp0
  have hgx : dist (v.base_point (convex_comb_preserved x x' t)) (v.base_point x) ≤ dist (convex_comb_preserved x x' t) x := projection_map_nonexpansive v _ x
  have hgx' : dist (v.base_point (convex_comb_preserved x x' t)) (v.base_point x') ≤ dist (convex_comb_preserved x x' t) x' := projection_map_nonexpansive v _ x'
  have height_of_finite_family_nonneg : 0 ≤ t := ht.1
  have height_eq_one_when_in_ring : t ≤ 1 := ht.2
  have h1 : dist x (convex_comb_preserved x x' t) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 x x' x ht
    rw [dist_self] at h
    nlinarith [h]
  have h2 : dist x' (convex_comb_preserved x x' t) ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 x x' x' ht
    rw [dist_self, dist_comm x' x] at h
    nlinarith [h]
  have term_vyzblb : dist (v.base_point (convex_comb_preserved x x' t)) (v.base_point x) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx 2
    rw [dist_comm (convex_comb_preserved x x' t) x] at h
    linarith
  have h_norm_sq_bound_9 : dist (v.base_point (convex_comb_preserved x x' t)) (v.base_point x') ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx' 2
    rw [dist_comm (convex_comb_preserved x x' t) x'] at h
    linarith
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 (v.base_point x) (v.base_point x') (v.base_point (convex_comb_preserved x x' t)) ht
  have h_weyl_norm := dist_sq_lower_bound_via_b v hx hx'
  have he := difference_nonneg v hx' hx
  have coroot_commutes_with_other_e := difference_nonneg v hx hx'
  have h_norm_sq_nonneg : 0 ≤ t * (1 - t) := mul_nonneg height_of_finite_family_nonneg (sub_nonneg.2 height_eq_one_when_in_ring)
  have hA : dist (v.base_point (convex_comb_preserved x x' t)) (convex_comb_preserved (v.base_point x) (v.base_point x') t) ^ 2 ≤
      t * (1 - t) * (dist x x' ^ 2 - dist (v.base_point x) (v.base_point x') ^ 2) := by
    nlinarith [derivation_valuation_transfer_from_hypotheses, mul_le_mul_of_nonneg_left term_vyzblb (sub_nonneg.2 height_eq_one_when_in_ring), mul_le_mul_of_nonneg_left h_norm_sq_bound_9 height_of_finite_family_nonneg]
  have hB : t * (1 - t) * (dist x x' ^ 2 - dist (v.base_point x) (v.base_point x') ^ 2) ≤
      t * (1 - t) * (2 * (negative_inner_sum v x' x + negative_inner_sum v x x')) :=
    mul_le_mul_of_nonneg_left (by linarith) h_norm_sq_nonneg
  have hC : t * (1 - t) * (2 * (negative_inner_sum v x' x + negative_inner_sum v x x')) ≤ (negative_inner_sum v x' x + negative_inner_sum v x x') / 2 := by
    nlinarith [mul_nonneg (add_nonneg he coroot_commutes_with_other_e) (sq_nonneg (t - 1 / 2))]
  have hd : dist (v.base_point (convex_comb_preserved x x' t)) (convex_comb_preserved (v.base_point x) (v.base_point x') t) ≤
      √((negative_inner_sum v x' x + negative_inner_sum v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hy0 : 0 ≤ norm_from_origin y := by unfold normed_smul_metric_space.norm_from_origin; exact dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hd hy0
  linarith [(abs_le.1 hlip).1, h_product_result, h3]

theorem convex_scalar_mul_bound {y x : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hx : x.step_mean = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.base_point x) ≤ v.b y (v.base_point (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  have key := convexity_inequality_bregman_additive_combinatorics_sieve v hy step_function_structure_entropy_decomposition_determinant.F_map_mean_zero hx ht'
  have h_sum_bound_22 : convex_comb_preserved (0 : step_function_structure_entropy_decomposition_determinant 𝔏) x (t : ℝ) = t • x := by
    rw [geodesic_eq_op _ _ ht']
    simp
  have moller_column_decomposition : negative_inner_sum v x 0 = 0 := by
    unfold negative_inner_sum
    rw [v.zero_equals_origin, v.b_at_origin_is_zero]
    simp [normed_smul_metric_space.inner_product_form, normed_smul_metric_space.norm_from_origin]
  have modular_difference_expression_derivative : negative_inner_sum v 0 x = 0 := by
    unfold negative_inner_sum
    rw [b_function_at_zero_vanishes]
    simp [normed_smul_metric_space.inner_product_form, normed_smul_metric_space.norm_from_origin, dist_comm (0 : step_function_structure_entropy_decomposition_determinant 𝔏) x]
  have b_at_zero : v.b y (v.base_point 0) = 0 := by rw [v.zero_equals_origin, v.b_at_origin_is_zero]
  rw [h_sum_bound_22, moller_column_decomposition, modular_difference_expression_derivative, b_at_zero] at key
  simpa using key

end additive_combinatorics_sieve
