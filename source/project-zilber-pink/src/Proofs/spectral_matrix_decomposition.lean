import Proofs.polynomial_integer_bounds
import Proofs.growth_bound_predicates_2
import Proofs.bounded_coefficients_polynomial
import Proofs.lattice_point_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.spectral_four_square
open Matrix Polynomial Finset
section
variable {R : Type} [CommRing R] (n : ℕ)
end
theorem spectral_matrix_decomposition_instance : spectral_matrix_decomposition_property_matrix_determinant_diophantine_approximation := fun m => by
  obtain ⟨c, l, r, l', h⟩ := fast_growing_bounds_algebraic.W.polynomial_four_square_bound m
  have := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.relation_monotone_zero_level l
  have := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.relation_monotone_zero_level l'
  exact ⟨c, r, h⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.spectral_four_square
