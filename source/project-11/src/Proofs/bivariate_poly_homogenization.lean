import Proofs.transcendental_derivation_data

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D

variable {R : Type*} [CommRing R]

def mv_to_univariate_eval_height_bound_transcendence (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def homogenized_coefficient_sum (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def lift_univariate_from_bivariate (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (mv_to_univariate_eval_height_bound_transcendence G).natDegree + ∑ j ∈ Finset.range (mv_to_univariate_eval_height_bound_transcendence G).natDegree,
    C (homogenized_coefficient_sum δ e ((mv_to_univariate_eval_height_bound_transcendence G).coeff j) * homogenized_coefficient_sum δ e
        (mv_to_univariate_eval_height_bound_transcendence G).leadingCoeff ^ ((mv_to_univariate_eval_height_bound_transcendence G).natDegree - 1 - j)) *
      X ^ j

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
