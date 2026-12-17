import Proofs.parametrization_height_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

def adjoin_subalgebra (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (analytic_growth_bounds F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C
      (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

def normalized_aeval (G : MvPolynomial (Fin 3) F) (u v : F) : (analytic_growth_bounds F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * adjoin_subalgebra u v G

def tensor_table_evaluate {L : Type} [Field L] (H : (analytic_growth_bounds L)[X]) (x y z : L) : L :=
  H.eval₂ (MvPolynomial.eval ![x, z]) y

def lift (L : Type) [Field L] [Algebra F L] (H : (analytic_growth_bounds F)[X]) : (analytic_growth_bounds L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
