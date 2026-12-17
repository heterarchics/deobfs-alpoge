module
public import Proofs.theta_series_shift_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def positive_definite_imaginary_set (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {τ | ((τ + τᵀ).map Complex.im).PosDef}

def linear_combination_sym {M : ℕ} (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M

def theta_summand_gaussian_theta_transformations_5 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℂ :=
  eval (linear_combination_sym c n) P * exp (Real.pi * I * (linear_combination_sym c n ⬝ᵥ τ *ᵥ linear_combination_sym c n) +
    2 * Real.pi * I * (linear_combination_sym c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

def generalized_theta_series_gaussian_theta_transformations (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : derivation_rank_kernel_structure g M) : ℂ :=
  ∑' n : Fin g → ℤ, theta_summand_gaussian_theta_transformations_5 M P τ c n

def pair_product_from_option (D : Matrix (Fin g) (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  C (Real.pi * I) * ∑ i, ∑ j, C (D i j) * X i * X j

def complex_differentiability_on_positive_definite (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ τ ∈ positive_definite_imaginary_set g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
    DifferentiableAt ℂ (fun t : ℂ => F (τ + t • D)) 0

def local_uniform_bound_gaussian_theta_transformations : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ₀ : Matrix (Fin g) (Fin g) ℂ),
    τ₀ ∈ positive_definite_imaginary_set g → ∃ U ∈ 𝓝 τ₀, ∃ b : (Fin g → ℤ) → ℝ, Summable b ∧
      ∀ τ ∈ U, ∀ (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ), ‖theta_summand_gaussian_theta_transformations_5 M P τ c n‖ ≤ b n

def theta_series_analyticity_gaussian_theta_transformations_3 : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : derivation_rank_kernel_structure g M),
    complex_differentiability_on_positive_definite (fun τ => generalized_theta_series_gaussian_theta_transformations M P τ c) ∧
    ContinuousOn (fun τ => generalized_theta_series_gaussian_theta_transformations M P τ c) (positive_definite_imaginary_set g) ∧
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => generalized_theta_series_gaussian_theta_transformations M P (Matrix.of τ) c)
      {τ | Matrix.of τ ∈ positive_definite_imaginary_set g} ∧
    ∀ τ ∈ positive_definite_imaginary_set g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => generalized_theta_series_gaussian_theta_transformations M P (τ + t • D) c)
        (generalized_theta_series_gaussian_theta_transformations M (P * pair_product_from_option D) τ c) 0

def theta_series_special_values_gaussian_theta_transformations_3 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M),
    theta_series_zero_linear_term M τ c = generalized_theta_series_gaussian_theta_transformations M 1 τ c ∧
      (τ ∈ positive_definite_imaginary_set g → ∀ p : upper_triangle_indices g,
        theta_derivative_in_modular_direction M τ c p = generalized_theta_series_gaussian_theta_transformations M (X p.1.1 * X p.1.2) τ c)

def polynomial_combination_analyticity : Prop :=
  ∀ (g : ℕ) (σ : Type) (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, complex_differentiability_on_positive_definite (F s) ∧ ContinuousOn (F s) (positive_definite_imaginary_set g)) →
    ∀ P : MvPolynomial σ ℂ, complex_differentiability_on_positive_definite (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (positive_definite_imaginary_set g)

def frame_function_analyticity : Prop :=
  ∀ g M : ℕ, (∀ c : derivation_rank_kernel_structure g M, complex_differentiability_on_positive_definite (fun τ => theta_series_zero_linear_term M τ c) ∧
      ContinuousOn (fun τ => theta_series_zero_linear_term M τ c) (positive_definite_imaginary_set g)) ∧
    ∀ f : Frame g M, complex_differentiability_on_positive_definite (fun τ => extended_frame_determinant M τ f) ∧
      ContinuousOn (fun τ => extended_frame_determinant M τ f) (positive_definite_imaginary_set g)

def analytic_identity_on_upper_half_plane : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), complex_differentiability_on_positive_definite F →
    ∀ τ₀, symmetric_positive_definite_complex_matrix τ₀ → (∀ᶠ τ in 𝓝[{τ | symmetric_positive_definite_complex_matrix τ}] τ₀, F τ = 0) → ∀ τ, symmetric_positive_definite_complex_matrix τ → F τ = 0

def nonvanishing_set_preconnected_gaussian_theta_transformations : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), complex_differentiability_on_positive_definite F →
    ∀ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V → IsOpen V →
      IsPreconnected {τ | τ ∈ V ∧ symmetric_positive_definite_complex_matrix τ ∧ F τ ≠ 0}

def division_of_analytic_functions : Prop :=
  ∀ (g : ℕ) (σ : Type) [Finite σ] (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, complex_differentiability_on_positive_definite (F s) ∧ ContinuousOn (F s) (positive_definite_imaginary_set g)) →
    ∀ (P Q : MvPolynomial σ ℂ) (a : Polynomial (MvPolynomial σ ℂ)), a.Monic →
      (∃ τ, symmetric_positive_definite_complex_matrix τ ∧ aeval (fun s => F s τ) Q ≠ 0) →
      (∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (fun s => F s τ) Q ≠ 0 →
        (a.map (aeval (fun s => F s τ)).toRingHom).eval
          (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | symmetric_positive_definite_complex_matrix τ} ∧
        ∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P

def implication_prop_a_to_b : Prop := local_uniform_bound_gaussian_theta_transformations → theta_series_analyticity_gaussian_theta_transformations_3

def implication_prop_b_to_c : Prop := theta_series_analyticity_gaussian_theta_transformations_3 → theta_series_special_values_gaussian_theta_transformations_3

def implication_chain_bcd_to_e_gaussian_theta_transformations_3 : Prop :=
  theta_series_analyticity_gaussian_theta_transformations_3 → theta_series_special_values_gaussian_theta_transformations_3 → polynomial_combination_analyticity → frame_function_analyticity

def implication_chain_analytic_to_division : Prop :=
  polynomial_combination_analyticity → analytic_identity_on_upper_half_plane → nonvanishing_set_preconnected_gaussian_theta_transformations →
    division_of_analytic_functions

end bounded_height_framework_2.gaussian_theta_transformations
