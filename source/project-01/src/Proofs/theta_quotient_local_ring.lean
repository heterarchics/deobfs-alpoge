module
public import Proofs.theta_function_analyticity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial Filter Asymptotics Topology

variable {g : ℕ}

def nonvanishing_set (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M) :
    Set (Fin g → ℂ) :=
  {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0}

def quotient_function (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b c : derivation_rank_kernel_structure g M) :
    nonvanishing_set M τ b → ℂ :=
  fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b

def quotient_adjoin_algebra (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M) :
    Subalgebra ℂ (nonvanishing_set M τ b → ℂ) :=
  Algebra.adjoin ℂ (Set.range (quotient_function M τ b))

def evaluation_ideal_gaussian_theta_transformations_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z₀ : nonvanishing_set M τ b) : Ideal (quotient_adjoin_algebra M τ b) :=
  RingHom.ker ((Pi.evalRingHom (fun _ : nonvanishing_set M τ b => ℂ) z₀).comp
    (quotient_adjoin_algebra M τ b).val.toRingHom)

instance evaluation_ideal_is_prime_gaussian_theta_transformations_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : derivation_rank_kernel_structure g M) (z₀ : nonvanishing_set M τ b) : (evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀).IsPrime :=
  RingHom.ker_isPrime _

abbrev local_ring_at_point (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z₀ : nonvanishing_set M τ b) : Type :=
  Localization.AtPrime (evaluation_ideal_gaussian_theta_transformations_3 M τ b z₀)

def localized_generator_minus_value (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z₀ : nonvanishing_set M τ b) (I : Fin g → derivation_rank_kernel_structure g M) (j : Fin g) :
    quotient_adjoin_algebra M τ b :=
  ⟨quotient_function M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩ -
    algebraMap ℂ (quotient_adjoin_algebra M τ b) (quotient_function M τ b (I j) z₀)

def jacobian_determinant_of_ratios (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (I : Fin g → derivation_rank_kernel_structure g M) (z : Fin g → ℂ) : ℂ :=
  (Matrix.of fun j k : Fin g => fderiv ℂ
    (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z (Pi.single k 1)).det

def derivative_ratios_are_polynomial_gaussian_theta_transformations_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (b c : derivation_rank_kernel_structure g M) (k : Fin g),
      ∃ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ, ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 →
        fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w b) z (Pi.single k 1) =
          eval (fun a => theta_series_with_shift_gaussian_theta_transformations_3 M τ z a / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) P

def transcendence_degree_bound_gaussian_theta_transformations_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ b : derivation_rank_kernel_structure g M,
      Algebra.trdeg ℂ (quotient_adjoin_algebra M τ b) ≤ Fintype.card (Fin g)

def maximal_ideal_spanned_by_generators (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z₀ : nonvanishing_set M τ b) (I : Fin g → derivation_rank_kernel_structure g M) : Prop :=
  IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) =
    Ideal.span (Set.range fun j => algebraMap (quotient_adjoin_algebra M τ b) (local_ring_at_point M τ b z₀)
      (localized_generator_minus_value M τ b z₀ I j))

def nonvanishing_jacobian_implies_ideal_generation : Prop :=
  derivative_ratios_are_polynomial_gaussian_theta_transformations_3 → transcendence_degree_bound_gaussian_theta_transformations_2 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (b : derivation_rank_kernel_structure g M)
        (z₀ : nonvanishing_set M τ b) (I : Fin g → derivation_rank_kernel_structure g M),
        jacobian_determinant_of_ratios M τ b I z₀ ≠ 0 → maximal_ideal_spanned_by_generators M τ b z₀ I

def analytic_completion_and_order_bound (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z₀ : nonvanishing_set M τ b) : Prop :=
  (∀ (k : ℕ) (a : quotient_adjoin_algebra M τ b),
    (fun z : nonvanishing_set M τ b => (a : nonvanishing_set M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : nonvanishing_set M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) →
    algebraMap (quotient_adjoin_algebra M τ b) (local_ring_at_point M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (local_ring_at_point M τ b z₀) ^ k) ∧
  ∀ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ → ∀ k : ℕ, ∃ a : quotient_adjoin_algebra M τ b,
    (fun z : nonvanishing_set M τ b => H z - (a : nonvanishing_set M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : nonvanishing_set M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k)

def ideal_generation_implies_analytic_structure : Prop :=
  extended_ideal_properties → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ (b : derivation_rank_kernel_structure g M) (z₀ : nonvanishing_set M τ b) (I : Fin g → derivation_rank_kernel_structure g M),
      jacobian_determinant_of_ratios M τ b I z₀ ≠ 0 → maximal_ideal_spanned_by_generators M τ b z₀ I →
        analytic_completion_and_order_bound M τ b z₀

def analytic_division_property (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z₀ : nonvanishing_set M τ b) : Prop :=
  ∀ s t : quotient_adjoin_algebra M τ b,
    (∃ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (s : nonvanishing_set M τ b → ℂ) z = (t : nonvanishing_set M τ b → ℂ) z * H z) →
    ∃ u v : quotient_adjoin_algebra M τ b, (u : nonvanishing_set M τ b → ℂ) z₀ ≠ 0 ∧ s * u = t * v

def analytic_structure_implies_division_gaussian_theta_transformations_2 : Prop :=
  extended_ideal_properties → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ (b : derivation_rank_kernel_structure g M) (z₀ : nonvanishing_set M τ b),
      analytic_completion_and_order_bound M τ b z₀ → analytic_division_property M τ b z₀

def division_property_implies_main_result_gaussian_theta_transformations_3 : Prop :=
  extended_ideal_properties → algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ (b : derivation_rank_kernel_structure g M)
        (z₀ : nonvanishing_set M τ b), analytic_division_property M τ b z₀) →
    local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_2

end bounded_height_framework_2.gaussian_theta_transformations
