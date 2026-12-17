import Proofs.cone_bound_implication_chain
import Proofs.hermitian_matrix_constructions

noncomputable section

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.jacobian_and_gram_matrices

open bounded_height_framework_2.main_multivariable_approximation.matrix_constructions

variable {N n R P : ℕ}

def coord_change_map (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation P) (X : ℂ → complex_vector_main_multivariable_approximation N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (value i l)

def gram_matrix_from_jacobian (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (h : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation P) (X : ℂ → complex_vector_main_multivariable_approximation N)
    (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((coord_change_map value L X z).conjTranspose * hermitian_matrix_from_polynomial h (X z) * coord_change_map value L X z) a b

def weighted_sum_by_matrix (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation R) (z : ℂ) (j : Fin n) : complex_vector_main_multivariable_approximation R :=
  ∑ a, U z j a • c z a

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.jacobian_and_gram_matrices
