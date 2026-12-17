import Proofs.sieve_bilinear_implication_chain
import Proofs.lipschitz_variance_bounds
import Proofs.projection_orth_decomp
import Proofs.normed_cone_structure

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

theorem distance_bound_via_decomposition_holds : hypothesis_single_2 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu Z_satisfies_relation close valuation_bound_10
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.lift_sum_formula
  have height_zero_real : 0 ≤ r := hr ▸ norm_nonneg_normed_cone_structure_3 _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.filter_add_step q).b (t • x) n = t * (A.filter_add_step q).b x n := fun t x n => by
    rw [← (A.filter_add_step q).b_scales_linearly t 0, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
  have minimizer_stability : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.filter_add_step q).b x ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) - (A.filter_add_step q).b x' ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.filter_add_step q).g_lipschitz_and_bilinear_bound x x').2.2.2.2 _ chain_of_boxes.o ((A.filter_add_step q).g_lipschitz_and_bilinear_bound ((m : ℝ≥0) • y) x).2.1 (A.filter_add_step q).rank_zero_eq_zero
    rw [(A.filter_add_step q).b_at_origin_is_zero, (A.filter_add_step q).b_at_origin_is_zero, sub_zero, sub_zero, (A.filter_add_step q).dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.filter_add_step q).b (u i) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) := fun i => by
    have norm : p_adic_norm_formula (g i • y).is_rat_of = r := by
      rw [← hr, ← (A.filter_add_step q).dist_projection_to_origin_eq_norm, ← (A.filter_add_step q).dist_projection_to_origin_eq_norm, show (A.filter_add_step q).nonunit_iff_valuation_lt_one (g i • y) = g i • (A.filter_add_step q).nonunit_iff_valuation_lt_one y from
        (A.and_b_equivariance q (g i) y y chain_of_boxes.o).1, ← _root_.dist_smul (g i) ((A.filter_add_step q).nonunit_iff_valuation_lt_one y), (A.degree_scalar_mul_add_log q (g i) chain_of_boxes.o).2]
    have own := ((A.filter_add_step q).inner_product_and_distance_inequality (g i • y) ((m : ℝ≥0) • g i • y)).1
    have exists_structure_with_range_property := (abs_le.1 (E.global_zeta_properties.lipschitz_bound_b_two_variables (A.filter_add_step q) (g i • y) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y))
      ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • g i • y)))).1
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, norm, NNReal.coe_natCast] at own
    rw [norm] at exists_structure_with_range_property
    have low : m * (r ^ 2 - δ * r) ≤ (A.filter_add_step q).b (g i • y) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (Z_satisfies_relation i) height_zero_real]
    have := (abs_le.1 (minimizer_stability _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have select_by_onepoint := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at select_by_onepoint
  have fibre := (abs_le.1 (minimizer_stability _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.filter_add_step q).b h ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) - ∑ i, (A.filter_add_step q).b (u i) ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left valuation_bound_10 (∑ i, c i).coe_nonneg]
  simp only [masking_structure.dual_weighted_def, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
