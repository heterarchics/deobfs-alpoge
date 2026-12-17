import Proofs.constant_shift_index

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

def polynomial_a (r : ℕ) : MvPolynomial (index_type_convenience r) ℤ :=
  power_2 r 0 * (power_2 r 2 * X (index_type_convenience.q 1) + X index_type_convenience.index_one_index_type_convenience ^ r * power_2 r 1 * X (index_type_convenience.q 2))
def polynomial_b (r : ℕ) : MvPolynomial (index_type_convenience r) ℤ :=
  power_2 r 1 * (power_2 r 2 * X (index_type_convenience.q 0) - X index_type_convenience.index_zero_index_type_convenience ^ r * power_2 r 0 * X (index_type_convenience.q 2))

end bounded_height_framework.A
