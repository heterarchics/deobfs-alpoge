import Proofs.conjugate_approximation
import Proofs.divided_difference_polynomials

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem nonvanishing_determinant_from_weighted_sum : nonvanishing_determinant_condition := by
  intro s β Q hβ beta_ne_zero hQ
  exact polynomial_vandermonde_uniqueness_instance ℂ (∑ i, ((Q i).natDegree + 1)) s β Q hβ beta_ne_zero le_rfl
    fun k _ => hQ k

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
