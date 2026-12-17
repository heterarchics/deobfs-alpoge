import Proofs.sieve_bilinear_implication_chain
import Proofs.lipschitz_variance_bounds
import Proofs.orthogonal_pair_projection
import Proofs.normed_cone_structure_laws

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

theorem distance_bound_via_decomposition_holds : hypothesis_single_2 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu of_target close valuation_bound_10
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have poly_f : 0 ≤ r := hr ▸ sup_det_nonneg _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.prime_subgroup q).b (t • x) n = t * (A.prime_subgroup q).b x n := fun t x n => by
    rw [← (A.prime_subgroup q).b_scalar_linearity t 0, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
  have realized_L_lipschitz : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.prime_subgroup q).b x ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • y)) - (A.prime_subgroup q).b x' ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds x x').2.2.2.2 _ chain_of_boxes.o ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds ((m : ℝ≥0) • y) x).2.1 (A.prime_subgroup q).rank_of_zero_is_zero
    rw [(A.prime_subgroup q).bilinear_form_at_zero, (A.prime_subgroup q).bilinear_form_at_zero, sub_zero, sub_zero, (A.prime_subgroup q).norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, gauss_valuation_smul, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.prime_subgroup q).b (u i) ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • y)) := fun i => by
    have norm : hermitian_norm (g i • y).shift_by_neg_mean = r := by
      rw [← hr, ← (A.prime_subgroup q).norm_map_distance_to_origin, ← (A.prime_subgroup q).norm_map_distance_to_origin, show (A.prime_subgroup q).nonunit_iff_has_zero (g i • y) = g i • (A.prime_subgroup q).nonunit_iff_has_zero y from
        (A.embed_equivariant q (g i) y y chain_of_boxes.o).1, ← _root_.dist_smul (g i) ((A.prime_subgroup q).nonunit_iff_has_zero y), (A.degree_scalar_mult q (g i) chain_of_boxes.o).2]
    have own := ((A.prime_subgroup q).parallelogram_and_inner_product_inequality (g i • y) ((m : ℝ≥0) • g i • y)).1
    have indicator_weighted_sum_circuit_complexity_encoding := (abs_le.1 (E.compatible_shift_sequences.lipschitz_bound_b (A.prime_subgroup q) (g i • y) ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • y))
      ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • g i • y)))).1
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, bregman_smul_right, dist_self_eq_norm_sq, norm, NNReal.coe_natCast] at own
    rw [norm] at indicator_weighted_sum_circuit_complexity_encoding
    have low : m * (r ^ 2 - δ * r) ≤ (A.prime_subgroup q).b (g i • y) ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (of_target i) poly_f]
    have := (abs_le.1 (realized_L_lipschitz _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have pair_from_finset := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at pair_from_finset
  have fibre := (abs_le.1 (realized_L_lipschitz _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.prime_subgroup q).b h ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • y)) - ∑ i, (A.prime_subgroup q).b (u i) ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left valuation_bound_10 (∑ i, c i).coe_nonneg]
  simp only [masking_structure.dual_weighted_def, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
