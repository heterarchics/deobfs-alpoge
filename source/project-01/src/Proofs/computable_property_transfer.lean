import Proofs.covering_existence_nf
import Proofs.p_adic_norm_condition
import Proofs.computable_field_existence
import Proofs.eigenvalue_period_relation
import Proofs.scaling_lattice_identity
import Proofs.adic_galois_invariance
import Proofs.computable_growth_regularity

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

theorem computable_matrix_existence.computable_function_property_transfer {β : ℕ → ℕ} (h : computable_matrix_existence β) (hβ : Computable β) :
    computable_bound_existence_matrix_quadratic_forms_3 β :=
  main_property_of_beta hβ motive_character_torsion_finiteness_result motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 (frames_implies motive_character_torsion_finiteness_result (h.computable_implies_prop_a hβ))
    (computable_growth_implies_growth hβ (h.factorial_matrix_bound hβ)) holds_matrix_quadratic_forms_3 p_adic_invariance_discriminant_criterion_result span_membership_from_condition_matrix_quadratic_forms_2

theorem constant_function_satisfies_opaque_property [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (field : computable_add_mul_on_algebraic_closure) (search : computable_classification)
    (h : elimination_height_bounds.height_bound_system ∨ bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) (b : ℕ) : lattice_function_correctness fun _ => b :=
  have ⟨_, _, h, level⟩ := height_bound_family_with_divisibility_existence h
  computable_field_completeness field (.const b) (good_implies holds_matrix_quadratic_forms_3)
    ((constant_bound_from_divisibility h level b).computable_function_property_transfer (.const b)) search

theorem search_yields_main_computability (search : computable_classification) : main_computability_assumption :=
  ⟨primcodable_field_existence, fun field => ⟨fun h => constant_function_satisfies_opaque_property field search (.inl h), fun h =>
    computable_field_completeness field .id (good_implies holds_matrix_quadratic_forms_3) ((identity_satisfies_bound h).computable_function_property_transfer .id) search⟩⟩

end matrix_quadratic_forms_2
