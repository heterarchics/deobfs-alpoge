import Proofs.density_counting_properties
import Proofs.bounded_cardinality_density
import Proofs.normal_closure_galois
import Proofs.cycle_type_frobenius_lift
import Proofs.inertia_ramification

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.bounded_model_framework
open malle_conjecture_number_field_counting

theorem core_implies_properties {C : ℕ → ℕ} (core : bounded_discriminant_counting C) :
    ramification_counting (cubed_degree_constant C) ∧ fixed_discriminant_counting (cubed_degree_constant C) ∧
      discriminant_bound_counting (cubed_degree_constant C) ∧ index_restricted_counting (cubed_degree_constant C) ∧
      class_group_torsion_bound_number_field_counting_bounds_3 (polynomial_degree_constant (cubed_degree_constant C)) :=
  have h := core_implies_transformed_property core
  ⟨h, property_implies_density_counting_properties_2 h, property_implies_density_counting_properties_3 h, property_implies_density_counting_properties_4
      (valuation_radical_condition.galois_discriminant_divisibility.main_implication_chain_holds_galois_discriminant_divisibility valuation_radical_condition.galois_discriminant_divisibility.main_theorem_3
          valuation_radical_condition.galois_discriminant_divisibility.galois_discriminant_divisibility_placeholder) h,
    derive_from_bound (compose_bound_property h)⟩

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.bounded_model_framework
