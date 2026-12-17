import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions

noncomputable section

namespace bounded_height_framework.main_multivariable_approximation.rank_one_correction

open matrix_constructions

variable {N R : ℕ}

def rank_one_correction_2 (y : complex_vector_main_multivariable_approximation N) (l : Fin N) : complex_vector_main_multivariable_approximation N :=
  fun k => (if l = k then 1 else 0) - y l * star (y k) / (squared_norm_sum_main_multivariable_approximation y : ℂ)

def action_2 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (y : complex_vector_main_multivariable_approximation N) : ℝ :=
  (∑ l, product_upper_set (hermitian_matrix_from_polynomial c y) fun i => rank_one_correction_2 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k)) / squared_norm_sum_main_multivariable_approximation y

end bounded_height_framework.main_multivariable_approximation.rank_one_correction
