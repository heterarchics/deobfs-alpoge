import Proofs.axiom_bundle_chains

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def conditional_proposition : Prop := morphism_pair_property holds_free_lattice_evaluation → main_theorem_statement_theta_series_lie_algebra

end theta_series_lie_algebra.siegel_parabolic_covering
