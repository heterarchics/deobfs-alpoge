import Proofs.sieve_height_bounds
import Proofs.lipschitz_variance_bounds
import Proofs.sup_convolution_approximation
import Proofs.normed_cone_structure
import Proofs.geodesic_convexity_inequality

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace distance_squared_lower_bounds
theorem preserves_binary_op {L : Type*} [valued_complete_lattice L] (u w : step_function_structure_entropy_decomposition_determinant L) : (u ⊞₂ w).is_rat_of = u.is_rat_of ⊞₂ w.is_rat_of := by
  symm
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity,
    step_function_structure_entropy_decomposition_determinant.step_add_compose, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem quadratic_inequality_bound_distance_squared_lower_bounds {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)
theorem dist_squared_lower_bound_distance_squared_lower_bounds_2 {x x' : step_function_structure_entropy_decomposition_determinant 𝔏} {c : ℝ} (h : v.b x' (v.nonunit_iff_valuation_lt_one x) - fin_sum_inclusion x.is_rat_of x'.is_rat_of ≤ c)
    (h' : v.b x (v.nonunit_iff_valuation_lt_one x') - fin_sum_inclusion x'.is_rat_of x.is_rat_of ≤ c) :
    dist x.is_rat_of x'.is_rat_of ^ 2 - 6 * c - 4 * (p_adic_norm_formula x.is_rat_of * √c) ≤ dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') ^ 2 := by
  have short : ∀ y z, dist (v.nonunit_iff_valuation_lt_one y) (v.nonunit_iff_valuation_lt_one z) ≤ dist y.is_rat_of z.is_rat_of := fun y z => (v.g_lipschitz_and_bilinear_bound y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').is_rat_of = x.is_rat_of ⊞₂ (2 : ℝ≥0) • x'.is_rat_of := by rw [preserves_binary_op, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
  have h_inner_prod_ineq : fin_sum_inclusion x.is_rat_of x'.is_rat_of + 2 * p_adic_norm_formula x'.is_rat_of ^ 2 ≤ fin_sum_inclusion x'.is_rat_of (x.is_rat_of ⊞₂ (2 : ℝ≥0) • x'.is_rat_of) := by
    have := additive_pairing x'.is_rat_of x.is_rat_of ((2 : ℝ≥0) • x'.is_rat_of)
    rwa [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, hermitian_trace_form_symmetric, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.nonunit_iff_valuation_lt_one (x ⊞₂ x')) (v.nonunit_iff_valuation_lt_one x) ≤ p_adic_norm_formula x'.is_rat_of := E.global_zeta_properties.translation_distance_bound_group_action_invariance v x x'
  have d₁₂ : dist (v.nonunit_iff_valuation_lt_one (x ⊞₂ x')) (v.nonunit_iff_valuation_lt_one (x ⊞₂ (2 : ℝ≥0) • x')) ≤ p_adic_norm_formula x'.is_rat_of := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.is_rat_of = x'.is_rat_of ⊞₂ x'.is_rat_of := by
      simpa only [one_smul, one_add_one_eq_two] using (op_smul_add 1 1 x'.is_rat_of).symm
    rw [two, preserves_binary_op, e]
    simpa only [dist_self, zero_add, dist_op_right] using shift_preserves_distance_orthogonal_shift_algebra x.is_rat_of x'.is_rat_of x.is_rat_of (x'.is_rat_of ⊞₂ x'.is_rat_of)
  have h_shifted_norm_bound : p_adic_norm_formula x'.is_rat_of ^ 2 - 2 * (c / 2) ≤ (dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine quadratic_inequality_bound_distance_squared_lower_bounds ?_
    have minimizer_stability := (abs_le.1 (E.global_zeta_properties.lipschitz_bound_b_two_variables v x' (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.inner_product_and_distance_inequality x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have Z_satisfies_relation : dist (v.nonunit_iff_valuation_lt_one (x ⊞₂ x')) (mid (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((midpoint_distance_upper_bound_convex_geometry_busemann _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have tail_span : p_adic_norm_formula x.is_rat_of ^ 2 - 2 * (c + p_adic_norm_formula x.is_rat_of * √c) ≤
      dist (v.nonunit_iff_valuation_lt_one x') (mid (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine quadratic_inequality_bound_distance_squared_lower_bounds ?_
    have minimizer_stability := (abs_le.1 (E.global_zeta_properties.lipschitz_bound_b_two_variables v x (v.nonunit_iff_valuation_lt_one x') (v.nonunit_iff_valuation_lt_one (x ⊞₂ x')))).1
    have low := (v.inner_product_and_distance_inequality x (x ⊞₂ x')).1
    have sup := additive_pairing x.is_rat_of x.is_rat_of x'.is_rat_of
    have three_way_shifted_sum := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.nonunit_iff_valuation_lt_one x') (v.nonunit_iff_valuation_lt_one (x ⊞₂ x')) _).trans
      (add_le_add le_rfl Z_satisfies_relation)) (norm_nonneg_normed_cone_structure_3 x.is_rat_of)
    rw [preserves_binary_op] at low
    rw [norm_sq_eq_sq_norm] at sup
    rw [hermitian_trace_form_symmetric] at h'
    linarith
  have side : dist (v.nonunit_iff_valuation_lt_one x') (v.nonunit_iff_valuation_lt_one (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ p_adic_norm_formula x.is_rat_of ^ 2 + p_adic_norm_formula x'.is_rat_of ^ 2 + 2 * fin_sum_inclusion x.is_rat_of x'.is_rat_of := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_sq_expansion_normed_cone_structure, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, NNReal.coe_ofNat]
    linarith
  have cn := midpoint_distance_upper_bound_convex_geometry_busemann (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one (x ⊞₂ (2 : ℝ≥0) • x')) (v.nonunit_iff_valuation_lt_one x')
  rw [dist_sq_expansion_normed_cone_structure, dist_comm]
  linarith
end distance_squared_lower_bounds

theorem bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_3 : bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_2 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.inner_product_and_distance_inequality x x').1) (hermitian_trace_form_symmetric x.is_rat_of x'.is_rat_of ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).is_rat_of = mid x.is_rat_of x'.is_rat_of := by
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, distance_squared_lower_bounds.preserves_binary_op, midpoint_eq_half_midpoint_sum, one_div]
  have unit_factor_two : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.nonunit_iff_valuation_lt_one ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nonunit_iff_valuation_lt_one x) ≤ 1 / 2 * dist x.is_rat_of x'.is_rat_of := by
    refine (v.g_lipschitz_and_bilinear_bound _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, geodesic_distance_property _ _ unit_factor_two]
  have d₂ : dist (v.nonunit_iff_valuation_lt_one ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nonunit_iff_valuation_lt_one x') ≤ (1 - 1 / 2) * dist x.is_rat_of x'.is_rat_of := by
    refine (v.g_lipschitz_and_bilinear_bound _ _).1.trans_eq ?_
    rw [mean, mid, geodesic_dist_to_endpoint _ _ unit_factor_two]
  have Z_satisfies_relation : dist (v.nonunit_iff_valuation_lt_one ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x')) ≤ √(2 * c + p_adic_norm_formula x.is_rat_of * √c) := by
    refine Real.le_sqrt_of_sq_le ((midpoint_distance_upper_bound_convex_geometry_busemann _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := distance_squared_lower_bounds.dist_squared_lower_bound_distance_squared_lower_bounds_2 v h h'
    linarith
  have extended_config_implies_main := v.bilinear_form_is_continuous T (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') _ unit_factor_two
  have minimizer_stability := (abs_le.1 (E.global_zeta_properties.lipschitz_bound_b_two_variables v T (v.nonunit_iff_valuation_lt_one ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x')))).1
  have := mul_le_mul_of_nonneg_left Z_satisfies_relation (norm_nonneg_normed_cone_structure_3 T.is_rat_of)
  rw [mid] at minimizer_stability this
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
