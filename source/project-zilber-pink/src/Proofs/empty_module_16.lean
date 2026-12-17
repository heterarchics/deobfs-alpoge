import Proofs.rational_function_closure
import Proofs.matrix_derivatives_symmetry
import Proofs.algebraic_independence_degree_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
end theta_series_lie_algebra
