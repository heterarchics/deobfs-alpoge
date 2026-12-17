import Proofs.sieve_height_bounds
import Proofs.lipschitz_variance_bounds
import Proofs.sup_convolution_lattice
import Proofs.normed_cone_structure_laws
import Proofs.geodesic_convexity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace distance_squared_lower_bounds
theorem sup_additivity_of_projection {L : Type*} [valued_complete_lattice L] (u w : step_function_structure_entropy_decomposition_determinant L) : (u ⊞₂ w).shift_by_neg_mean = u.shift_by_neg_mean ⊞₂ w.shift_by_neg_mean := by
  symm
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem quadratic_inequality_bound_distance_squared_lower_bounds {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : surjective_valuation_structure 𝔏)
theorem dist_squared_lower_bound_distance_squared_lower_bounds_2 {x x' : step_function_structure_entropy_decomposition_determinant 𝔏} {c : ℝ} (h : v.b x' (v.nonunit_iff_has_zero x) - inner_product_def x.shift_by_neg_mean x'.shift_by_neg_mean ≤ c)
    (h' : v.b x (v.nonunit_iff_has_zero x') - inner_product_def x'.shift_by_neg_mean x.shift_by_neg_mean ≤ c) :
    dist x.shift_by_neg_mean x'.shift_by_neg_mean ^ 2 - 6 * c - 4 * (hermitian_norm x.shift_by_neg_mean * √c) ≤ dist (v.nonunit_iff_has_zero x) (v.nonunit_iff_has_zero x') ^ 2 := by
  have short : ∀ y z, dist (v.nonunit_iff_has_zero y) (v.nonunit_iff_has_zero z) ≤ dist y.shift_by_neg_mean z.shift_by_neg_mean := fun y z => (v.norm_map_lipschitz_and_bilinear_bounds y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').shift_by_neg_mean = x.shift_by_neg_mean ⊞₂ (2 : ℝ≥0) • x'.shift_by_neg_mean := by rw [sup_additivity_of_projection, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps]
  have h_inner_prod_ineq : inner_product_def x.shift_by_neg_mean x'.shift_by_neg_mean + 2 * hermitian_norm x'.shift_by_neg_mean ^ 2 ≤ inner_product_def x'.shift_by_neg_mean (x.shift_by_neg_mean ⊞₂ (2 : ℝ≥0) • x'.shift_by_neg_mean) := by
    have := inner_add_le_right x'.shift_by_neg_mean x.shift_by_neg_mean ((2 : ℝ≥0) • x'.shift_by_neg_mean)
    rwa [bregman_smul_right, dist_self_eq_norm_sq, dist_symm_normed_cone_structure, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.nonunit_iff_has_zero (x ⊞₂ x')) (v.nonunit_iff_has_zero x) ≤ hermitian_norm x'.shift_by_neg_mean := E.compatible_shift_sequences.translation_distance_bound_group_action_invariance v x x'
  have d₁₂ : dist (v.nonunit_iff_has_zero (x ⊞₂ x')) (v.nonunit_iff_has_zero (x ⊞₂ (2 : ℝ≥0) • x')) ≤ hermitian_norm x'.shift_by_neg_mean := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.shift_by_neg_mean = x'.shift_by_neg_mean ⊞₂ x'.shift_by_neg_mean := by
      simpa only [one_smul, one_add_one_eq_two] using (midpoint_smul_add 1 1 x'.shift_by_neg_mean).symm
    rw [two, sup_additivity_of_projection, e]
    simpa only [dist_self, zero_add, dist_self_add_eq_norm] using shift_isometry x.shift_by_neg_mean x'.shift_by_neg_mean x.shift_by_neg_mean (x'.shift_by_neg_mean ⊞₂ x'.shift_by_neg_mean)
  have h_shifted_norm_bound : hermitian_norm x'.shift_by_neg_mean ^ 2 - 2 * (c / 2) ≤ (dist (v.nonunit_iff_has_zero x) (v.nonunit_iff_has_zero (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine quadratic_inequality_bound_distance_squared_lower_bounds ?_
    have realized_L_lipschitz := (abs_le.1 (E.compatible_shift_sequences.lipschitz_bound_b v x' (v.nonunit_iff_has_zero x) (v.nonunit_iff_has_zero (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.parallelogram_and_inner_product_inequality x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have of_target : dist (v.nonunit_iff_has_zero (x ⊞₂ x')) (mid (v.nonunit_iff_has_zero x) (v.nonunit_iff_has_zero (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((midpoint_distance_inequality_convex_geometry_busemann _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have tail_span : hermitian_norm x.shift_by_neg_mean ^ 2 - 2 * (c + hermitian_norm x.shift_by_neg_mean * √c) ≤
      dist (v.nonunit_iff_has_zero x') (mid (v.nonunit_iff_has_zero x) (v.nonunit_iff_has_zero (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine quadratic_inequality_bound_distance_squared_lower_bounds ?_
    have realized_L_lipschitz := (abs_le.1 (E.compatible_shift_sequences.lipschitz_bound_b v x (v.nonunit_iff_has_zero x') (v.nonunit_iff_has_zero (x ⊞₂ x')))).1
    have low := (v.parallelogram_and_inner_product_inequality x (x ⊞₂ x')).1
    have sup := inner_add_le_right x.shift_by_neg_mean x.shift_by_neg_mean x'.shift_by_neg_mean
    have triangular_map := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.nonunit_iff_has_zero x') (v.nonunit_iff_has_zero (x ⊞₂ x')) _).trans
      (add_le_add le_rfl of_target)) (sup_det_nonneg x.shift_by_neg_mean)
    rw [sup_additivity_of_projection] at low
    rw [dist_self_eq_norm_sq] at sup
    rw [dist_symm_normed_cone_structure] at h'
    linarith
  have side : dist (v.nonunit_iff_has_zero x') (v.nonunit_iff_has_zero (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ hermitian_norm x.shift_by_neg_mean ^ 2 + hermitian_norm x'.shift_by_neg_mean ^ 2 + 2 * inner_product_def x.shift_by_neg_mean x'.shift_by_neg_mean := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_sq_formula_geodesic_square_embedding, norm_add_sq_2, gauss_valuation_smul, bregman_smul_right, NNReal.coe_ofNat]
    linarith
  have cn := midpoint_distance_inequality_convex_geometry_busemann (v.nonunit_iff_has_zero x) (v.nonunit_iff_has_zero (x ⊞₂ (2 : ℝ≥0) • x')) (v.nonunit_iff_has_zero x')
  rw [dist_sq_formula_geodesic_square_embedding, dist_comm]
  linarith
end distance_squared_lower_bounds

theorem bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_3 : bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_2 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.parallelogram_and_inner_product_inequality x x').1) (dist_symm_normed_cone_structure x.shift_by_neg_mean x'.shift_by_neg_mean ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).shift_by_neg_mean = mid x.shift_by_neg_mean x'.shift_by_neg_mean := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, distance_squared_lower_bounds.sup_additivity_of_projection, mid_eq_half_smul_midpoint, one_div]
  have pair_of_fin2 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.nonunit_iff_has_zero ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nonunit_iff_has_zero x) ≤ 1 / 2 * dist x.shift_by_neg_mean x'.shift_by_neg_mean := by
    refine (v.norm_map_lipschitz_and_bilinear_bounds _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, geodesic_dist_from_start _ _ pair_of_fin2]
  have d₂ : dist (v.nonunit_iff_has_zero ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nonunit_iff_has_zero x') ≤ (1 - 1 / 2) * dist x.shift_by_neg_mean x'.shift_by_neg_mean := by
    refine (v.norm_map_lipschitz_and_bilinear_bounds _ _).1.trans_eq ?_
    rw [mean, mid, geodesic_dist_to_end _ _ pair_of_fin2]
  have of_target : dist (v.nonunit_iff_has_zero ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nonunit_iff_has_zero x) (v.nonunit_iff_has_zero x')) ≤ √(2 * c + hermitian_norm x.shift_by_neg_mean * √c) := by
    refine Real.le_sqrt_of_sq_le ((midpoint_distance_inequality_convex_geometry_busemann _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := distance_squared_lower_bounds.dist_squared_lower_bound_distance_squared_lower_bounds_2 v h h'
    linarith
  have extended_config_implies_main := v.b_is_additive T (v.nonunit_iff_has_zero x) (v.nonunit_iff_has_zero x') _ pair_of_fin2
  have realized_L_lipschitz := (abs_le.1 (E.compatible_shift_sequences.lipschitz_bound_b v T (v.nonunit_iff_has_zero ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nonunit_iff_has_zero x) (v.nonunit_iff_has_zero x')))).1
  have := mul_le_mul_of_nonneg_left of_target (sup_det_nonneg T.shift_by_neg_mean)
  rw [mid] at realized_L_lipschitz this
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
