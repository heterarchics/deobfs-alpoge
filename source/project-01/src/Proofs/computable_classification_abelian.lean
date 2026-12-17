import Proofs.computability_field_structure
import Proofs.computable_config_encoding
import Proofs.computable_property_transfer
import Proofs.scheme_morphism_identity

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

theorem cone_lift_structure.implies_matrix_quadratic_forms_3 {K : field_structure_def} {x : constraint_data_type} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} (h : cone_lift_structure x A) (k : cone_lift_structure x B) :
    isomorphic_divisor_classes A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact equivalence_preserves_zero_witness c c' (fun y => (h y).trans (k y).symm) z z'

theorem computable_classification_assertion : computable_classification := implies_main_result_matrix_quadratic_forms computability_structure_from_field

theorem main_computability_assumption_assertion : main_computability_assumption := search_yields_main_computability computable_classification_assertion

theorem constant_function_primcodable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (field : computable_add_mul_on_algebraic_closure) (h : bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) (b : ℕ) :
    lattice_function_correctness fun _ => b := constant_function_satisfies_opaque_property field computable_classification_assertion (.inr h) b

end matrix_quadratic_forms_2
