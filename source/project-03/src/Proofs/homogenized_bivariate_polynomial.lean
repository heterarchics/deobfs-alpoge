import Proofs.transcendence_valuation_bounds

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module D

variable {R : Type*} [CommRing R]

def mv_to_univariate_eval_height_bound_transcendence (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def substitution_transform (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def homogenized_bivariate_polynomial (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (mv_to_univariate_eval_height_bound_transcendence G).natDegree + ∑ j ∈ Finset.range (mv_to_univariate_eval_height_bound_transcendence G).natDegree,
    C (substitution_transform δ e ((mv_to_univariate_eval_height_bound_transcendence G).coeff j) * substitution_transform δ e (mv_to_univariate_eval_height_bound_transcendence G).leadingCoeff ^ ((mv_to_univariate_eval_height_bound_transcendence G).natDegree - 1 - j)) *
      X ^ j

end bounded_height_framework.height_bound_transcendence
