import Proofs.matrix_poly_decomposition
import Proofs.linear_map_determinant
import Proofs.admissible_transform_automorphic
import Proofs.automorphic_transfer_hypotheses_3

set_option autoImplicit false
namespace automorphic_transfer_framework.linear_map_determinant_properties
theorem den (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (property_N : structural_axioms) : nullstellensatz_closure := fun _ _ _ h₀ _ _ _ _ e =>
  main_lie_theorem e a.l.seminorm_axioms_2 a.l.symplectic_embedding_axioms_2 a.l.orbit_decomposition_axioms_2 a.l.complex_conjugation_axioms_2 a.G.f.complexification_tensor_lift a.G.f.gram_det_bounds x.hc x.congruence_lift_step property_N h₀
theorem property_linear_map_determinant_properties_2 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (property_N : structural_axioms) : matrix_factorization_prop := fun _ _ _ h₀ _ _ _ _ e _ h =>
  ⟨fun _ _ => existence_of_invertible_change_of_basis property_N h₀, existence_of_polynomial_matrix_with_adjoint_identity e property_N h₀ a.l.complex_conjugation_axioms_2 x.hc x.congruence_lift_step h⟩
theorem imaginary_part_invariance (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (property_N : structural_axioms) : decomposition_bound_prop := fun _ _ _ h₀ _ _ _ _ e => mu_linear_decomposition_bound e a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 a.G.f.complexification_tensor_lift property_N h₀
end automorphic_transfer_framework.linear_map_determinant_properties
