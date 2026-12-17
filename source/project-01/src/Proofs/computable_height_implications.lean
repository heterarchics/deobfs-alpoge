import Proofs.root_of_unity_integral_matrix
import Proofs.lattice_property_transfer
import Proofs.character_torsion_finiteness
import Proofs.matrix_quadratic_computability
import Proofs.twisted_conjugation_action
import Proofs.matrix_quadratic_forms_divisibility
import Proofs.torsion_compatibility_morphisms
import Proofs.computable_uniform_bounds
import Proofs.polarization_lattice_approximation
import Proofs.bounded_number_field_existence
import Proofs.equivariant_matrix_forms
import Proofs.height_bound_witness_2

namespace matrix_quadratic_forms_2

variable {β : ℕ → ℕ}

theorem computable_matrix_existence.computable_implies_prop_a (h : computable_matrix_existence β) (hβ : Computable β) : computable_characteristic_bound β :=
  computable_beta_witness hβ motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 unconditional_trivial_conclusion (computable_beta_implies_property hβ h) (main_result_matrix_quadratic_forms_3 group_action_matrix_factorial_bound)

theorem computable_matrix_existence.factorial_matrix_bound (h : computable_matrix_existence β) (hβ : Computable β) : computable_two_arg_lattice_bound β :=
  computable_two_arg_lattice_bound_from_inputs hβ computable_lattice_bound_exists_matrix_quadratic_forms_2 matrix_condition_transfer h

theorem computable_matrix_existence.computable_implies_prop_c (h : computable_matrix_existence β) (hβ : Computable β) : computable_uniform_bound_matrix_quadratic_forms β :=
  computable_beta_extension hβ motive_character_torsion_finiteness_result motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 (h.computable_implies_prop_a hβ) (growth_condition_preservation_matrix_quadratic_forms hβ (h.factorial_matrix_bound hβ))
    finite_bound_galois_representations

theorem disjunction_implies_result (h : elimination_height_bounds.height_bound_system ∨ bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) : unbounded_search_property :=
  have ⟨_, _, h, level⟩ := height_bound_family_with_divisibility_existence h
  constant_implies fun b => (constant_bound_from_divisibility h level b).computable_implies_prop_c (.const b)

theorem hypothesis_implies_result (h : elimination_height_bounds.exists_computable_pair_relation_with_computability) : bounded_search_property_matrix_quadratic_forms_2 :=
  identity_implies ((identity_satisfies_bound h).computable_implies_prop_c .id)

end matrix_quadratic_forms_2
