import Proofs.index_type_injections

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open MvPolynomial

variable (R : Type) [CommRing R] {N q d : ℕ}

def product_power_vars (G : ℕ) (f : Fin q) : MvPolynomial (index_type_injections N q d) R := ∏ i : Fin N, X (index_type_injections.u f i) ^ G

def product_exclude_one (G : ℕ) (f : Fin q) : MvPolynomial (index_type_injections N q d) R := ∏ f' ∈ Finset.univ.erase f, product_power_vars R G f'

def constraint_polynomial_system_witt_vector_filtration_2 (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ)
    (j₁ j₂ : Fin N)
    (e G gaussian_summability_and_fourier_approximation r : ℕ) : variable_type_height_and_lattice_definitions N q d → MvPolynomial (index_type_injections N q d) R
  | .inl (ρ, i, b) => X (index_type_injections.n ρ i b) - X (index_type_injections.case_2 ρ) * constant_one_embedding R B (h_lift_growth_bound ρ) i b
  | .inr (.inl ρ) => X (index_type_injections.n' ρ) - X (index_type_injections.case_2 ρ) * X index_type_injections.sc_nnreal
  | .inr (.inr (.inl k)) =>
    ![X index_type_injections.constant_1 - (∑ ρ : Fin d, X (index_type_injections.case_2 ρ)) ^ e * X index_type_injections.sc_nnreal,
      X index_type_injections.constant_2 - X index_type_injections.constant_1 * ∏ f : Fin q, product_power_vars R G f] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * constant_one_embedding R B f i b - X (index_type_injections.u f i) ^ r * X
      (index_type_injections.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (index_type_injections.A f) * product_exclude_one R G f) - C (M : R) ^ gaussian_summability_and_fourier_approximation,
      C (M₀ : R) * signed_minor_determinant R j₁ - X index_type_injections.g * X index_type_injections.a,
      C (M₀ : R) * (signed_minor_determinant R j₂ + C (pair_element : R) * signed_minor_determinant R j₁) - X index_type_injections.g * X index_type_injections.var_four,
      X index_type_injections.var_six * X index_type_injections.a + X index_type_injections.var_seven * X index_type_injections.var_four - C (M₀ : R)] k

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
