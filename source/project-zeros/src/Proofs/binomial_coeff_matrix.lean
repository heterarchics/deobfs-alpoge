module

public import Proofs.node_poly_submodule_lift

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.polynomial_coefficient_matrix_and_unipotent

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds

variable {k : ℕ} (node : Fin k → ℤ)

def fin_product_equiv_polynomial_coefficient_matrix_and_unipotent (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := finProdFinEquiv

def polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent (R : ℕ) : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℤ :=
  Matrix.of fun n left_cancel_J_mul_Jprime => (Polynomial.X ^ (left_cancel_J_mul_Jprime.2 : ℕ) * node_polynomial node ^ (left_cancel_J_mul_Jprime.1 : ℕ)).coeff n

def binomial_power_matrix (c : ℤ) (e : ℕ) : Matrix (Fin e) (Fin e) ℤ :=
  Matrix.of fun m n => c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ)


end spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.polynomial_coefficient_matrix_and_unipotent
