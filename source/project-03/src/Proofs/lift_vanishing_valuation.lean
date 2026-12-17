module
public import Proofs.polynomial_lifting_vanishing
public import Proofs.valuation_unit_condition
public import Proofs.valuation_shift_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial witt_vector_length_two
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K]

namespace witness_data_linear_recurrence_and_polynomial_bounds
variable {M : perfect_ring_data p k K A} {E : α → A} {c : witness_data_linear_recurrence_and_polynomial_bounds M E} {P : place_type_measure_minkowski_constructions k K}

theorem exists_lift_vanishing_at_point (c : witness_data_linear_recurrence_and_polynomial_bounds M E) : ∃ φ : M.Lift, φ.digit_value c.x = 0 :=
  M.exists_lift_vanishing_at_u (d := dual_derivation k (M.red c.x)) (by rw [differential_at_tangent_vector_of_unit c.coordinate_field_transcendental_separable]; exact one_ne_zero)

theorem good_function_structure_probabilistic_independence_bounds.lift_implies_vanishing_condition (h : c.good_function_structure_probabilistic_independence_bounds P) : ∃ φ : M.Lift, M.is_integral_over_adjoin E P φ := by
  obtain ⟨φ, hφ⟩ := c.exists_lift_vanishing_at_point
  exact ⟨φ, h.integral_lift_vanishing (by rw [hφ, map_zero]; exact zero_le)⟩

omit [CharP K p] in
theorem good_function_structure_probabilistic_independence_bounds.reduction_valuation_is_zero (h : c.good_function_structure_probabilistic_independence_bounds P) : finsupp_valuation k (M.red c.x) P = 0 := by
  rw [eq_char_p_frobenius_coefficients c.coordinate_field_transcendental_separable]
  exact valuation_derivative_bound_linear_recurrence_and_polynomial_bounds.implies_zero_linear_recurrence_and_polynomial_bounds h (c.monic.map _) c.aeval_G_is_zero_lifting_and_vanishing_conditions c.adjoin_conjugate_ranges_is_top

omit [CharP K p] in
theorem good_function_structure_probabilistic_independence_bounds.valuation_exponential_formula (hx : dual_separation_condition k M.pair_def) (h : c.good_function_structure_probabilistic_independence_bounds P) :
    P.1 (dual_derivation k M.pair_def (M.red c.x)) = WithZero.exp (finsupp_valuation k M.pair_def P) := by
  have hf : dual_derivation k M.pair_def (M.red c.x) ≠ 0 := (tangent_vector_iff_differential_nonzero hx).1 c.coordinate_field_transcendental_separable
  have h1 := DFunLike.congr_fun (additive_char_p_frobenius_coefficients_2 hx c.coordinate_field_transcendental_separable) P
  rw [Finsupp.add_apply, valuation_of_element, h.reduction_valuation_is_zero] at h1
  rw [place_type_measure_minkowski_constructions.v_as_polynomial_in_V P hf]
  congr 1
  omega

theorem good_function_structure_probabilistic_independence_bounds.membership_in_span (hx : dual_separation_condition k M.pair_def) (h : c.good_function_structure_probabilistic_independence_bounds P) : M.exponential_value_achieved E P :=
  ⟨c.x, h.good_poly_x_in_set, h.valuation_exponential_formula hx⟩

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem derivative_condition_implies_property_P (hx : P.1 (M.red c.x) ≤ 1) {U : k[X][Y]} {n : K}
    (h : aevalAeval (M.red c.x) (M.red c.y) (derivative (restrict_witt_vector_polynomial c.G) * U) = n) (hn : P.1 n = 1) :
    c.good_function_structure_probabilistic_independence_bounds P := by
  have hy := valuation_y_bound_from_monic_poly P (c.monic.map _) c.aeval_G_is_zero_lifting_and_vanishing_conditions hx
  have hD := valuation_le_one_on_aevalAeval P hx hy (derivative (restrict_witt_vector_polynomial c.G))
  have hU := valuation_le_one_on_aevalAeval P hx hy U
  have hle : P.1 n ≤ P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (restrict_witt_vector_polynomial c.G))) := by
    rw [← h, map_mul, map_mul]
    exact mul_le_of_le_one_right' hU
  unfold good_function_structure_probabilistic_independence_bounds valuation_derivative_bound_linear_recurrence_and_polynomial_bounds
  rw [hn] at hle
  exact ⟨hx, le_antisymm hD hle⟩

end witness_data_linear_recurrence_and_polynomial_bounds
end bounded_height_framework.linear_recurrence_and_polynomial_bounds
