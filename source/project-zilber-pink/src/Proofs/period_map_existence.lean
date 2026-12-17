import Proofs.shimura_period_map
import Proofs.lie_algebra_faithful_matrix
import Proofs.automorphic_transfer_hypotheses_3

set_option autoImplicit false
namespace automorphic_transfer_framework.analytic_matrix_symplectic.bounded_height_algebraic_element
theorem exists_decomposition (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : existence_of_period_map := fun g r 𝔲 s =>
  let ⟨n, D, ρ, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := lie_subalgebra_matrix_realization a.l.seminorm_axioms_2 a.l.orbit_stabilizer_axioms_2 y.zero_is_symplectic g r 𝔲
  ⟨n, D, ρ, h1, h2, h3, h4, h5, s, reduction_coordinate_height_dichotomy⟩
end automorphic_transfer_framework.analytic_matrix_symplectic.bounded_height_algebraic_element
