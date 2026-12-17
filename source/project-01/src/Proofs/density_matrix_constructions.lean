import Proofs.viscosity_solution_equiv

noncomputable section

open Matrix

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.density_matrix_constructions

variable {N R : ℕ}

def density_matrix_from_vectors (s : Fin R → complex_vector_main_multivariable_approximation N) (c : Matrix (Fin R) (Fin R) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, ∑ k, c i k • vecMulVec (s k) (star (s i))

def complement_matrix_density_matrix_constructions (y : complex_vector_main_multivariable_approximation N) : Matrix (Fin N) (Fin N) ℂ := 1 - vecMulVec y (star y)

def normalized_submatrix_determinant_sum (n : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ α : Fin n → Fin N, (L.submatrix α α).det.re) / n.factorial

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.density_matrix_constructions
