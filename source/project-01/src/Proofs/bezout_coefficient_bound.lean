import Proofs.witt_vector_height_bounds
import Proofs.shear_map_polynomial_properties
import Proofs.dehomogenize_preserves
import Proofs.dehomogenize_univariate_poly
import Proofs.poly_swap_reversal_separability
import Proofs.sylvester_bezout_bound
import Proofs.discriminant_log_house

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix
open MvPolynomial NumberField bounded_height_framework_2.number_field_data bounded_height_framework_2.height_bound_framework

theorem bezout_coefficient_bound_holds : bezout_coefficient_bound_witt_vector_height_bounds_3 := by
  intro F _ _ q j G B hq hG hsq height_zero_one_bound hB h_deg
  have h_upper_unipotent_eq : shifted_polynomial_algebraic_number_theory_minkowski j G = shear_map (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, -⟩ := shear_is_ring_homomorphism (𝓞 F) (j : 𝓞 F) G
  have hsq_sum : Squarefree (map (algebraMap (𝓞 F) F) (shifted_polynomial_algebraic_number_theory_minkowski j G)) := by
    rw [h_upper_unipotent_eq, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, map_natCast]
    exact main_result_121 shear_is_ring_homomorphism F _ _ hsq
  exact main_result_65 reversal_coefficient_formula_holds reversal_degree_separability_holds bezout_identity_for_separable_polynomial_holds F q (shifted_polynomial_algebraic_number_theory_minkowski j G) B hq (hhom q hG) hsq_sum height_zero_one_bound hB h_deg

end bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix
