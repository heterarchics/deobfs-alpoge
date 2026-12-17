import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.matrix_constructions

variable {N n R : ℕ}

def nonvanishing_extension (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N) (X : ℂ → complex_vector_main_multivariable_approximation N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)

def hermitian_matrix_from_polynomial (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) : Matrix (Fin R) (Fin R) ℂ :=
  Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (squared_norm_sum_main_multivariable_approximation y : ℂ)) (c i j)

def conjugated_product_matrix (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N) (X : ℂ → complex_vector_main_multivariable_approximation N) (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((nonvanishing_extension σ L X z).conjTranspose * hermitian_matrix_from_polynomial c (X z) * nonvanishing_extension σ L X z) a b

def matrix_vector_apply_matrix_constructions (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → complex_vector_main_multivariable_approximation N) (z : ℂ) (j : Fin n) : complex_vector_main_multivariable_approximation N :=
  ∑ a, U z j a • B z a

end bounded_height_framework.main_multivariable_approximation.matrix_constructions
