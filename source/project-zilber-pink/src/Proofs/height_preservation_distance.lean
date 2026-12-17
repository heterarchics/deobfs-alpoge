import Proofs.box_convolution_bounds_2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace box_integral_distance_bound

theorem preservation_of_height_condition (A : masking_structure) (P : A.e7_structure) {y : A.M.F} {δ R : ℝ} (hy : step_function_is_staircase y δ R) : step_function_is_staircase (A.field_map P y) δ R :=
  hy.map_step_function _ _ _

theorem integral_step_distance_formula (A : masking_structure) (P : A.e7_structure) {y z : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    ∫ p, |p.1 - p.2| ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (A.field_map P (y ⊞₂ z)) (A.field_map P y ⊞₂ A.field_map P z) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        valued_lattice.rel ((A.field_map P (y ⊞₂ z)).step (i : ℝ)) ((A.field_map P y ⊞₂ A.field_map P z).step (i : ℝ)) := by
  have my : step_function_is_staircase y 1 R := bounded_at_one_iff.2 hy
  have lifting_with_ring_hom : step_function_is_staircase z 1 R := bounded_at_one_iff.2 hz
  have hw := preservation_of_height_condition A P (my.box one_pos lifting_with_ring_hom)
  have hw' := (preservation_of_height_condition A P my).box one_pos (preservation_of_height_condition A P lifting_with_ring_hom)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_difference_equals_twice_relative_integral (by simp only [masking_structure.map_preserves_lattice_configuration_box_element_3, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]),
    integral_of_step_function_via_riemann_sum one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => valued_lattice.rel_zero_of_le (by rw [hw'.scaled_component_has.low a (two ▸ ha)]; exact le_top))
      (fun a ha => valued_lattice.rel_zero_of_le (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]

end box_integral_distance_bound

open box_integral_distance_bound in
theorem box_axiom_from_step_and_eq (step : box_reduction_bound) (eq : box_index_step_function) : box_integral_distance_bound := by
  intro A y z R P s successor_x frobenius_lift_degree_bound_result hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i successor_x frobenius_lift_degree_bound_result hy hz
  rw [← Finset.mul_sum] at bound
  simp only [integral_step_distance_formula A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
