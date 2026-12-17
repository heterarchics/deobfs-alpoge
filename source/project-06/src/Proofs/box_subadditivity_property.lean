import Proofs.convolution_index_submodularity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem box_property_implies_subadditivity_conclusion (box : triangle_and_distance_bounds) (non_injectivity_valuation_under_equivariance : modular_lattice_convolution.prime_delta_bound) : subadditivity_bound_bilinear_form_box_bounds_2 := by
  intro A q n y z R hn hR successor_x cubic_polynomial_log_height_main_inequality hy hz
  have nonvanishing_log_representation : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : step_function_is_staircase y 1 R := bounded_iff.2 hy
  have hz' : step_function_is_staircase z 1 R := bounded_iff.2 hz
  have col := mul_le_mul_of_nonneg_left (non_injectivity_valuation_under_equivariance A one_pos successor_x cubic_polynomial_log_height_main_inequality hy' hz' q n hn) nonvanishing_log_representation
  have part := (box A y z R hR successor_x cubic_polynomial_log_height_main_inequality hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [masking_structure.dual_weighted_def]
  nlinarith [part, col]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
