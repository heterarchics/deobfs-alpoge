module
public import Proofs.shifted_box_lattice_injectivity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial NumberField

variable {g M : ℕ}

def root_of_unity_gaussian_theta_transformations (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))

def cone_element_scalar_mult (hM : 0 < M) (k : ℕ) (c : derivation_rank_kernel_structure g M) : derivation_rank_kernel_structure g M :=
  (c.1, fun j => ⟨k * (c.2 j : ℕ) % M, Nat.mod_lt _ hM⟩)

def twisting_factor (M k : ℕ) (c : derivation_rank_kernel_structure g M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M)

def galois_equivariance_property_gaussian_theta_transformations (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
        ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
          (∀ ζ : L, i ζ = root_of_unity_gaussian_theta_transformations M 1 → s ζ = root_of_unity_gaussian_theta_transformations M k) →
          ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), symmetric_positive_definite_complex_matrix τ' ∧
            RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ (twisting_factor M k) ∧
            (fun c => twisting_factor M k c * theta_series_zero_linear_term M τ' (σ c)) = κ • (s ∘ y)

def twisted_period_function_convergence (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
        ∃ m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g,
          ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
            (∀ ζ : L, i ζ = root_of_unity_gaussian_theta_transformations M 1 → s ζ = root_of_unity_gaussian_theta_transformations M k) →
            ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
            ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), symmetric_positive_definite_complex_matrix τ' →
              RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ (twisting_factor M k) →
              (fun c => twisting_factor M k c * theta_series_zero_linear_term M τ' (σ c)) = κ • (s ∘ y) →
              ∀ᵐ z, twisted_jacobian_determinant_eval hM m₀ s τ' σ (twisting_factor M k) z =
                κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def period_integral_bound (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L) (κ : ℂ),
      theta_series_zero_linear_term M τ = κ • (i ∘ y) → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g,
          (∀ᵐ z, twisted_jacobian_determinant_eval hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          exterior_power_integral_condition hM ρ y m₀ N₁

def main_existence_statement_gaussian_theta_transformations_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    galois_equivariance_property_gaussian_theta_transformations g M hM ∧ twisted_period_function_convergence g M hM ∧ period_integral_bound g M hM N₁

def reduced_existence_statement : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    field_extension_degree_bound_gaussian_theta_transformations g M hM N₁

def galois_embedding_factorization_gaussian_theta_transformations_3 : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (L : Type) [Field L] (i s : L →+* ℂ),
    (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    (∃ ζ : L, i ζ = root_of_unity_gaussian_theta_transformations M 1) ∧
      ∃ k : ℕ, Nat.Coprime k M ∧ ∀ ζ : L, i ζ = root_of_unity_gaussian_theta_transformations M 1 → s ζ = root_of_unity_gaussian_theta_transformations M k

def equivariant_permutation_exists_gaussian_theta_transformations_2 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), Nat.Coprime k M →
    ∃ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, ∀ c, σ c = cone_element_scalar_mult hM k c

def norm_and_identity_conditions : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ),
    (∀ c : derivation_rank_kernel_structure g M, ‖twisting_factor M k c‖ = 1) ∧
      (∀ c : derivation_rank_kernel_structure g M, cone_element_scalar_mult hM 1 c = c) ∧
      (∀ c : derivation_rank_kernel_structure g M, twisting_factor M 1 c = 1)

def period_matrix_identity_simplification_gaussian_theta_transformations_2 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
    evaluation_ideal_gaussian_theta_transformations_4 L i τ M (Equiv.refl _) (fun _ => 1) = extended_vanishing_ideal L i τ M

def conditional_main_implication_gaussian_theta_transformations_2 : Prop :=
  galois_embedding_factorization_gaussian_theta_transformations_3 → equivariant_permutation_exists_gaussian_theta_transformations_2 → norm_and_identity_conditions → period_matrix_identity_simplification_gaussian_theta_transformations_2 →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), galois_equivariance_property_gaussian_theta_transformations g M hM → twisted_period_function_convergence g M hM →
      period_integral_bound g M hM N₁ → field_extension_degree_bound_gaussian_theta_transformations g M hM N₁

def embedding_extension_exists_gaussian_theta_transformations_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i s : L →+* ℂ), ∃ φ : ℂ ≃+* ℂ, ∀ a, φ (i a) = s a

def twisted_period_equivalence (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), symmetric_positive_definite_complex_matrix τ' ∧
        (fun c => twisting_factor M k c * theta_series_zero_linear_term M τ' (σ c)) = κ • (φ ∘ theta_series_zero_linear_term M τ) ∧
        ∀ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
          (∀ z, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0) ↔
            ∀ z, eval (fun c => twisting_factor M k c * theta_series_with_shift_gaussian_theta_transformations_3 M τ' z (σ c))
              (P.map (φ : ℂ →+* ℂ)) = 0

def conditional_period_property_implication : Prop :=
  galois_embedding_factorization_gaussian_theta_transformations_3 → embedding_extension_exists_gaussian_theta_transformations_3 →
    ∀ (g M : ℕ) (hM : 0 < M), twisted_period_equivalence g M hM → galois_equivariance_property_gaussian_theta_transformations g M hM

end bounded_height_framework_2.gaussian_theta_transformations
