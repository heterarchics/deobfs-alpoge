module

public import Proofs.bilinear_lipschitz_bounds
import Proofs.projection_nonexpansive_b_vanishing

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem convexity_inequality_bregman_additive_combinatorics_sieve {y x x' : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hx : x.step_mean = 0) (hx' : x'.step_mean = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.nonunit_iff_valuation_lt_one x) + t * v.b y (v.nonunit_iff_valuation_lt_one x') - p_adic_norm_formula y * √((codimension_irreducible_component_dimension_3 v x' x + codimension_irreducible_component_dimension_3 v x x') / 2) ≤
      v.b y (v.nonunit_iff_valuation_lt_one (to_transfer_data x x' t)) := by
  have hvol : ∀ z : step_function_structure_entropy_decomposition_determinant 𝔏, v.atom_2 (v.nonunit_iff_valuation_lt_one z) = 0 := fun z => (v.g_lipschitz_and_bilinear_bound z z).2.1
  have hmem : ∀ z : step_function_structure_entropy_decomposition_determinant 𝔏, v.nonunit_iff_valuation_lt_one z ∈ {n ∈ v.B | v.atom_2 n = 0} := fun z => ⟨v.g_maps_into_B z, hvol z⟩
  have hp0 : v.atom_2 (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') t) = 0 :=
    (v.level_set_zero_is_nonempty.convex _ (hmem x) _ (hmem x') t ht).2
  have h_product_result : (1 - t) * v.b y (v.nonunit_iff_valuation_lt_one x) + t * v.b y (v.nonunit_iff_valuation_lt_one x') ≤ v.b y (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') t) :=
    v.bilinear_form_is_continuous y _ _ t ht
  have hlip := b_lipschitz_in_n_additive_combinatorics_sieve v hy (hvol (to_transfer_data x x' t)) hp0
  have hgx : dist (v.nonunit_iff_valuation_lt_one (to_transfer_data x x' t)) (v.nonunit_iff_valuation_lt_one x) ≤ dist (to_transfer_data x x' t) x := projection_map_nonexpansive v _ x
  have hgx' : dist (v.nonunit_iff_valuation_lt_one (to_transfer_data x x' t)) (v.nonunit_iff_valuation_lt_one x') ≤ dist (to_transfer_data x x' t) x' := projection_map_nonexpansive v _ x'
  have height_of_finite_family_nonneg : 0 ≤ t := ht.1
  have main_hypothesis_bundle_instance : t ≤ 1 := ht.2
  have h1 : dist x (to_transfer_data x x' t) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 x x' x ht
    rw [dist_self] at h
    nlinarith [h]
  have h2 : dist x' (to_transfer_data x x' t) ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 x x' x' ht
    rw [dist_self, dist_comm x' x] at h
    nlinarith [h]
  have term_uknuil : dist (v.nonunit_iff_valuation_lt_one (to_transfer_data x x' t)) (v.nonunit_iff_valuation_lt_one x) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx 2
    rw [dist_comm (to_transfer_data x x' t) x] at h
    linarith
  have h_norm_sq_bound_4 : dist (v.nonunit_iff_valuation_lt_one (to_transfer_data x x' t)) (v.nonunit_iff_valuation_lt_one x') ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx' 2
    rw [dist_comm (to_transfer_data x x' t) x'] at h
    linarith
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') (v.nonunit_iff_valuation_lt_one (to_transfer_data x x' t)) ht
  have h_weyl_norm := valuation_comap_le v hx hx'
  have he := difference_nonneg v hx' hx
  have coroot_commutes_with_other_e := difference_nonneg v hx hx'
  have h_norm_sq_nonneg : 0 ≤ t * (1 - t) := mul_nonneg height_of_finite_family_nonneg (sub_nonneg.2 main_hypothesis_bundle_instance)
  have hA : dist (v.nonunit_iff_valuation_lt_one (to_transfer_data x x' t)) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') t) ^ 2 ≤
      t * (1 - t) * (dist x x' ^ 2 - dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') ^ 2) := by
    nlinarith [derivation_valuation_transfer_from_hypotheses, mul_le_mul_of_nonneg_left term_uknuil (sub_nonneg.2 main_hypothesis_bundle_instance), mul_le_mul_of_nonneg_left h_norm_sq_bound_4 height_of_finite_family_nonneg]
  have hB : t * (1 - t) * (dist x x' ^ 2 - dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') ^ 2) ≤
      t * (1 - t) * (2 * (codimension_irreducible_component_dimension_3 v x' x + codimension_irreducible_component_dimension_3 v x x')) :=
    mul_le_mul_of_nonneg_left (by linarith) h_norm_sq_nonneg
  have hC : t * (1 - t) * (2 * (codimension_irreducible_component_dimension_3 v x' x + codimension_irreducible_component_dimension_3 v x x')) ≤ (codimension_irreducible_component_dimension_3 v x' x + codimension_irreducible_component_dimension_3 v x x') / 2 := by
    nlinarith [mul_nonneg (add_nonneg he coroot_commutes_with_other_e) (sq_nonneg (t - 1 / 2))]
  have hd : dist (v.nonunit_iff_valuation_lt_one (to_transfer_data x x' t)) (to_transfer_data (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') t) ≤
      √((codimension_irreducible_component_dimension_3 v x' x + codimension_irreducible_component_dimension_3 v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hy0 : 0 ≤ p_adic_norm_formula y := by unfold normed_smul_metric_space.p_adic_norm_formula; exact dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hd hy0
  linarith [(abs_le.1 hlip).1, h_product_result, h3]

theorem convex_scalar_mul_bound {y x : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hx : x.step_mean = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.nonunit_iff_valuation_lt_one x) ≤ v.b y (v.nonunit_iff_valuation_lt_one (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  have key := convexity_inequality_bregman_additive_combinatorics_sieve v hy step_function_structure_entropy_decomposition_determinant.F_map_mean_zero hx ht'
  have h_sum_bound_20 : to_transfer_data (0 : step_function_structure_entropy_decomposition_determinant 𝔏) x (t : ℝ) = t • x := by
    rw [geodesic_eq_op _ _ ht']
    simp
  have moller_column_decomposition : codimension_irreducible_component_dimension_3 v x 0 = 0 := by
    unfold codimension_irreducible_component_dimension_3
    rw [v.norm_zero_eq_zero_integer_to_real_norm_bounds, v.b_at_origin_is_zero]
    simp [normed_smul_metric_space.fin_sum_inclusion, normed_smul_metric_space.p_adic_norm_formula]
  have modular_difference_expression_derivative : codimension_irreducible_component_dimension_3 v 0 x = 0 := by
    unfold codimension_irreducible_component_dimension_3
    rw [b_function_at_zero_vanishes]
    simp [normed_smul_metric_space.fin_sum_inclusion, normed_smul_metric_space.p_adic_norm_formula, dist_comm (0 : step_function_structure_entropy_decomposition_determinant 𝔏) x]
  have b_at_zero : v.b y (v.nonunit_iff_valuation_lt_one 0) = 0 := by rw [v.norm_zero_eq_zero_integer_to_real_norm_bounds, v.b_at_origin_is_zero]
  rw [h_sum_bound_20, moller_column_decomposition, modular_difference_expression_derivative, b_at_zero] at key
  simpa using key

end additive_combinatorics_sieve
