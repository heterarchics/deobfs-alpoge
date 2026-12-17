import Proofs.ideal_sheaf_implication_chain

namespace bounded_height_framework_2.main_multivariable_approximation.formally_smooth_jacobian

open MvPolynomial

variable {k F : Type} [Field k] [CommRing F] [Algebra k F] {N : ℕ}

noncomputable def jacobian_via_partial_derivatives (φ : MvPolynomial (Fin N) k →ₐ[k] F) (g : MvPolynomial (Fin N) k) :
    Fin N → F :=
  fun i => φ (pderiv i g)

end bounded_height_framework_2.main_multivariable_approximation.formally_smooth_jacobian
