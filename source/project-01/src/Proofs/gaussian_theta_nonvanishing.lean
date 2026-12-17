module
public import Proofs.theta_function_analyticity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial NumberField MeasureTheory

def unique_factorization_under_specialization (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
          ∀ (b : derivation_rank_kernel_structure g M) (φ : section_map_from_spec_open hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (section_map_from_spec_open hM ρ b) a) = i a) →
              haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
              UniqueFactorizationMonoid (Localization.AtPrime (RingHom.ker φ))

def generic_nonvanishing_condition_gaussian_theta_transformations (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ →
          ∀ (b : derivation_rank_kernel_structure g M) (φ : section_map_from_spec_open hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (section_map_from_spec_open hM ρ b) a) = i a) →
            ∀ z₀ : Fin g → ℂ,
            (∀ k : section_map_from_spec_open hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
              ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
                ((k : intermediate_field_from_ratio hM ρ) : F) z = φ k) →
            theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨normalized_evaluation hM ρ c / normalized_evaluation hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ b) →
            haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
            ∀ s t : section_map_from_spec_open hM ρ b, t ≠ 0 →
              IsRelPrime (algebraMap (section_map_from_spec_open hM ρ b) (Localization.AtPrime (RingHom.ker φ)) s)
                (algebraMap (section_map_from_spec_open hM ρ b) (Localization.AtPrime (RingHom.ker φ)) t) →
              (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)), IsOpen U ∧ z₀ ∈ U ∧
                AnalyticOnNhd ℂ H U ∧ ∀ᵐ z ∂(volume.restrict U),
                  twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
                    (((s : intermediate_field_from_ratio hM ρ) / (t : intermediate_field_from_ratio hM ρ) :
                      intermediate_field_from_ratio hM ρ) : F) z = H z) →
              φ t ≠ 0

def main_implication_hypothesis_gaussian_theta_transformations : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    unique_factorization_under_specialization g M hM ∧ generic_nonvanishing_condition_gaussian_theta_transformations g M hM) → local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_2

end bounded_height_framework_2.gaussian_theta_transformations
