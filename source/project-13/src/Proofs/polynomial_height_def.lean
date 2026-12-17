import Proofs.witt_vector_constant_coeff
import Proofs.monotone_bounded_height

namespace bounded_height_framework.polynomial_height_bounds_4
open NumberField Polynomial
section
variable {F : Type} [Field F]
variable [NumberField F]
noncomputable def height_of_mv_polynomial (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, diophantine_approximation_height_bounds.ht (P.coeff m)
end

end bounded_height_framework.polynomial_height_bounds_4
