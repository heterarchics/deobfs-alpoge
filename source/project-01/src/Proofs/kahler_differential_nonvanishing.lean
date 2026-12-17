module
public import Proofs.transcendence_weight_valuation
public import Proofs.twisted_polynomial_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Module IsDedekindDomain MvPolynomial

variable {g M : ℕ}

section affine_cover_data_matrix_quadratic_forms

variable {L F : Type} [Field L] [Field F] [Algebra L F]

def section_map_from_spec_open (hM : 0 < M) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (b : derivation_rank_kernel_structure g M) : Subalgebra L (intermediate_field_from_ratio hM ρ) :=
  Algebra.adjoin L ({k | IsAlgebraic L k} ∪
    Set.range fun c => normalized_evaluation hM ρ c / normalized_evaluation hM ρ b)

def integral_closure_with_ratios [NumberField L] (hM : 0 < M)
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (b : derivation_rank_kernel_structure g M) :
    Subring (intermediate_field_from_ratio hM ρ) :=
  Subring.closure ({k | ((algebraMap L (intermediate_field_from_ratio hM ρ)).comp
      (algebraMap (𝓞 L) L)).IsIntegralElem k} ∪
    Set.range fun c => normalized_evaluation hM ρ c / normalized_evaluation hM ρ b)

def exterior_power_from_kahler_derivations (hM : 0 < M) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (b : derivation_rank_kernel_structure g M) (I : Fin g → derivation_rank_kernel_structure g M) :
    ⋀[intermediate_field_from_ratio hM ρ]^g Ω[intermediate_field_from_ratio hM ρ⁄L] :=
  exteriorPower.ιMulti _ g fun j =>
    KaehlerDifferential.D L _ (normalized_evaluation hM ρ (I j) / normalized_evaluation hM ρ b)

end affine_cover_data_matrix_quadratic_forms

def form_representable_over_subring {L K : Type} [Field L] [Field K] [Algebra L K] (S : Subring K) (c : K)
    (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (u : Fin n → Fin g → Kˣ), (∀ j, a j ∈ S) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K g
      (fun i => ((u j i : K)⁻¹) • KaehlerDifferential.D L K (u j i))

namespace transcendence_basis_data_gaussian_theta_transformations

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g)

def uniform_nonvanishing_at_height_one : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K'),
    (∀ c' : L', w'.valuation L' c' ≤ 1 → algebraMap L' K' c' ∈ O) →
      kaehler_form_in_subring O (algebraMap L K' c) (m.canonical_kahler_generator L' K')

def form_representable_by_finitely_many_subrings : Prop :=
  ∃ (c : L) (n : ℕ) (S : Fin n → Subring K), c ≠ 0 ∧
    (∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K a ∈ O) → ∃ k, S k ≤ O.toSubring) ∧
    ∀ k, form_representable_over_subring (S k) (algebraMap L K c) (m.canonical_kahler_generator L K)

end transcendence_basis_data_gaussian_theta_transformations

def compatibility_under_height_one_specialization : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')), compatible_valuations w w' →
    ∀ c : L, local_height_contribution_gaussian_theta_transformations w w' (algebraMap L L' c) = local_height_contribution_gaussian_theta_transformations w w c

def nonvanishing_of_period_matrix_gaussian_theta_transformations_2 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ c : derivation_rank_kernel_structure g M, ∃ z : Fin g → ℂ, theta_series_with_shift_gaussian_theta_transformations_3 M τ z c ≠ 0

def nonvanishing_in_arithmetic_setting : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), kernel_equals_evaluation_ideal L i τ M F ρ →
        ∀ c, normalized_evaluation hM ρ c ≠ 0

def lattice_implies_arithmetic_nonvanishing_gaussian_theta_transformations_3 : Prop := nonvanishing_of_period_matrix_gaussian_theta_transformations_2 → nonvanishing_in_arithmetic_setting

def bounded_ratios_in_valuation_subring : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), kernel_equals_evaluation_ideal L i τ M F ρ →
        ∀ O : ValuationSubring (intermediate_field_from_ratio hM ρ), ∃ b, ∀ c,
          normalized_evaluation hM ρ c / normalized_evaluation hM ρ b ∈ O

def nonvanishing_implies_bounded_ratios : Prop := nonvanishing_in_arithmetic_setting → bounded_ratios_in_valuation_subring

def differential_form_expansion_in_adjoined_basis : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∀ b, ∃ (n : ℕ) (a : Fin n → intermediate_field_from_ratio hM ρ)
            (I : Fin n → Fin g → derivation_rank_kernel_structure g M), (∀ j, a j ∈ section_map_from_spec_open hM ρ b) ∧
              m.canonical_kahler_generator L (intermediate_field_from_ratio hM ρ) = ∑ j, a j • exterior_power_from_kahler_derivations hM ρ b (I j)

def uniform_representability_of_differential_forms : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∃ c : L, c ≠ 0 ∧ ∀ b, form_representable_over_subring (integral_closure_with_ratios hM ρ b)
            (algebraMap L (intermediate_field_from_ratio hM ρ) c) (m.canonical_kahler_generator L (intermediate_field_from_ratio hM ρ))

def nonvanishing_and_expansion_imply_representability : Prop := nonvanishing_in_arithmetic_setting → differential_form_expansion_in_adjoined_basis → uniform_representability_of_differential_forms

def uniform_height_bound_from : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          m.form_representable_by_finitely_many_subrings

def main_implication_chain_gaussian_theta_transformations_3 : Prop := bounded_ratios_in_valuation_subring → uniform_representability_of_differential_forms → uniform_height_bound_from

def implies_gaussian_theta_transformations_2 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g),
    m.form_representable_by_finitely_many_subrings → m.uniform_nonvanishing_at_height_one

def implies_height_upper_bound : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g),
    m.uniform_nonvanishing_at_height_one → ∃ c : L, c ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L), m.global_height_at_place w ≤ (local_height_contribution_gaussian_theta_transformations w w c : EReal)

def eventually_nonneg_height_with_primitive_root : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∀ᶠ w in Filter.cofinite, 0 ≤ m.global_height_at_place w

def bounded_and_nonneg_implies_finite_support : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g),
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.global_height_at_place w ≤ (local_height_contribution_gaussian_theta_transformations w w c : EReal)) →
    (∀ᶠ w in Filter.cofinite, 0 ≤ m.global_height_at_place w) → (Function.support m.global_height_at_place).Finite

def uniform_height_upper_bound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∃ c : L, c ≠ 0 ∧ ∀ w, m.global_height_at_place w ≤ (local_height_contribution_gaussian_theta_transformations w w c : EReal)

def uniform_bound_and_finite_support : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          (∃ c : L, c ≠ 0 ∧ ∀ w, m.global_height_at_place w ≤ (local_height_contribution_gaussian_theta_transformations w w c : EReal)) ∧
          (Function.support m.global_height_at_place).Finite

end bounded_height_framework_2.gaussian_theta_transformations
