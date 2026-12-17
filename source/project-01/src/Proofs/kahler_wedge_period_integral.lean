module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

def kaehler_differential_wedge_sum (L' : Type) {K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (f : Fin (g + 1) → K') : ⋀[K']^g Ω[K'⁄L'] :=
  ∑ k : Fin (g + 1), ((-1 : K') ^ (k : ℕ) * f k) •
    exteriorPower.ιMulti K' g (fun j : Fin g => KaehlerDifferential.D L' K' (f (k.succAbove j)))

def normalized_period_integral (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M) : ℂ :=
  extended_jacobian_determinant M τ z I / ((2 * Real.pi * Complex.I) ^ g * theta_series_zero_linear_term M τ b ^ 2)

def sum_component_selector (g M : ℕ) : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def weighted_homogeneous_annihilator_condition (g M N₁ : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M),
    ∃ (n : ℕ) (d : Fin n → MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℤ),
      (∀ j, (d j).IsWeightedHomogeneous (sum_component_selector g M) ((j + 1) * (g + 1))) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → theta_series_zero_linear_term M τ b ≠ 0 → ∀ z : Fin g → ℂ,
        (N₁ * normalized_period_integral M τ z I b) ^ n +
          ∑ j : Fin n, aeval (Sum.elim (fun c => theta_series_zero_linear_term M τ c / theta_series_zero_linear_term M τ b)
            (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)) (d j) *
            (N₁ * normalized_period_integral M τ z I b) ^ (n - 1 - (j : ℕ)) = 0

def uniform_divisibility_conjecture : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    weighted_homogeneous_annihilator_condition g M N₁

def kahler_wedge_scaling_identity_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (f : Fin (g + 1) → K'),
    f 0 ≠ 0 →
      f 0 ^ (g + 1) • exteriorPower.ιMulti K' g
          (fun j : Fin g => KaehlerDifferential.D L' K' (f j.succ / f 0)) =
        kaehler_differential_wedge_sum L' f

def kahler_wedge_multilinearity_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (ι : Type) [Fintype ι]
    (a : Fin (g + 1) → ι → L') (r : ι → K'),
    kaehler_differential_wedge_sum L' (fun j => ∑ c, algebraMap L' K' (a j c) * r c) =
      ∑ e : Fin (g + 1) → ι, (∏ j, algebraMap L' K' (a j (e j))) •
        kaehler_differential_wedge_sum L' (fun j => r (e j))

def period_lattice_generation : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (ω : ⋀[K]^g Ω[K⁄L]), ∃ e : K, ω = e • m.canonical_kahler_generator L K

def period_base_change_compatibility : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (f : Fin (g + 1) → K) (e : K),
    kaehler_differential_wedge_sum L f = e • m.canonical_kahler_generator L K →
      kaehler_differential_wedge_sum L' (fun j => algebraMap K K' (f j)) = algebraMap K K' e • m.canonical_kahler_generator L' K'

def period_nonvanishing_injection : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), symmetric_positive_definite_complex_matrix τ → kernel_equals_evaluation_ideal L i τ M F ρ →
    ∀ k : intermediate_field_from_ratio hM ρ,
      (∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (k : F) z = 0) → k = 0

def period_matrix_integral_property : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), symmetric_positive_definite_complex_matrix τ → kernel_equals_evaluation_ideal L i τ M F ρ →
    (∀ c, ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (normalized_evaluation hM ρ c : F) z =
      theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM)) ∧
    ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι L) (k : ι → intermediate_field_from_ratio hM ρ),
      ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ ((aeval k P : intermediate_field_from_ratio hM ρ) : F)
        z = eval₂ i (fun j => twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (k j : F) z) P

def period_matrix_divisibility_property : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L) (κ : ℂ),
      theta_series_zero_linear_term M τ = κ • (i ∘ y) → κ ≠ 0 →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g,
          (∀ᵐ z, twisted_jacobian_determinant_eval hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          ∀ (b : derivation_rank_kernel_structure g M) (e : Fin (g + 1) → derivation_rank_kernel_structure g M)
            (V : intermediate_field_from_ratio hM ρ), y b ≠ 0 →
            kaehler_differential_wedge_sum L (fun j => normalized_evaluation hM ρ (e j)) =
              V • (algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2) • m₀.canonical_kahler_generator L _) →
            ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (V : F) z =
              normalized_period_integral M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b /
                theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM) ^ (g + 1)

def main_period_property_implication : Prop :=
  kahler_wedge_scaling_identity_gaussian_theta_transformations_2 → kahler_wedge_multilinearity_gaussian_theta_transformations_2 → period_lattice_generation → period_base_change_compatibility →
    period_nonvanishing_injection → period_matrix_integral_property → period_matrix_divisibility_property → nonvanishing_on_divisible_level →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), 4 ∣ M → weighted_homogeneous_annihilator_condition g M N₁ →
      period_integral_bound g M hM N₁


def monic_polynomial_annihilation_property_gaussian_theta_transformations (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → derivation_rank_kernel_structure g M,
    ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℚ), q.Monic ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), symmetric_positive_definite_complex_matrix τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * theta_series_zero_linear_term M τ c)
            (fun c => (t : ℂ) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (extended_jacobian_determinant M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def uniform_monic_annihilation_implies_result_gaussian_theta_transformations_3 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → monic_polynomial_annihilation_property_gaussian_theta_transformations g M) →
    uniform_divisibility_conjecture

end bounded_height_framework_2.gaussian_theta_transformations
