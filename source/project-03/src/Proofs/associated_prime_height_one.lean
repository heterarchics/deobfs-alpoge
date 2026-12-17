module
public import Mathlib

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.admissible_family_coefficient_space

def local_maximal_associated_principal : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (a : A), a ≠ 0 →
    IsLocalRing.maximalIdeal A ∈ associatedPrimes A (A ⧸ Ideal.span {a}) →
    (IsLocalRing.maximalIdeal A).IsPrincipal

def associated_prime_height_one_integral_closure_weighted_homogeneous_2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (a : A) (P : Ideal A), a ≠ 0 → P ∈ associatedPrimes A (A ⧸ Ideal.span {a}) → P.height = 1

def principal_implies_height_one : Prop :=
  local_maximal_associated_principal → associated_prime_height_one_integral_closure_weighted_homogeneous_2

def finite_avoidance_regular_element : Prop :=
  ∀ (k A M : Type) [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] (V : Submodule k A),
    (∀ P ∈ associatedPrimes A M, ¬ (V : Set A) ⊆ P) →
    ∃ F : Finset (Submodule k A), (∀ U ∈ F, ¬ V ≤ U) ∧
      ∀ c ∈ V, (∀ U ∈ F, c ∉ U) → IsSMulRegular M c

def infinite_field_nonzero_avoidance_integral_closure_weighted_homogeneous_2 : Prop :=
  ∀ (k E : Type) [Field k] [Infinite k] [AddCommGroup E] [Module k E] (V : Submodule k E)
    (F : Finset (Submodule k E)), V ≠ ⊥ → (∀ U ∈ F, ¬ V ≤ U) →
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U

def span_avoidance_regular_quotient : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] {σ : Type} (χ : σ → A),
    (∀ P : Ideal A, P.IsPrime → Ideal.span (Set.range χ) ≤ P → 2 ≤ P.height) →
    ∀ h_sigma_2 ∈ Submodule.span k (Set.range χ), h_sigma_2 ≠ 0 →
    ∃ F : Finset (Submodule k A), (∀ U ∈ F, ¬ Submodule.span k (Set.range χ) ≤ U) ∧
      (∀ x_span ∈ Submodule.span k (Set.range χ), (∀ U ∈ F, x_span ∉ U) →
        IsSMulRegular (A ⧸ Ideal.span {h_sigma_2}) x_span) ∧
      ∃ x_span ∈ Submodule.span k (Set.range χ), x_span ≠ 0 ∧ IsSMulRegular (A ⧸ Ideal.span {h_sigma_2}) x_span

def coprime_power_factorization : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a →
    IsSMulRegular (A ⧸ Ideal.span {a}) b →
    ∀ (m n : ℕ) (u v : A), b ^ n * u = a ^ m * v → ∃ t, u = a ^ m * t ∧ v = b ^ n * t

def away_localization_coprime_lift_integral_closure_weighted_homogeneous_2 : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a → IsSMulRegular A b →
    (∀ (m n : ℕ) (u v : A), b ^ n * u = a ^ m * v → ∃ t, u = a ^ m * t ∧ v = b ^ n * t) →
    ∀ z : Localization.Away (a * b),
      (∃ (u : A) (m : ℕ), z * algebraMap A _ (a ^ m) = algebraMap A _ u) →
      (∃ (v : A) (n : ℕ), z * algebraMap A _ (b ^ n) = algebraMap A _ v) →
      ∃ t : A, z = algebraMap A _ t

def away_localization_common_denominator : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a → IsSMulRegular A b →
    IsSMulRegular (A ⧸ Ideal.span {a}) b →
    ∀ z : Localization.Away (a * b),
      (∃ (u : A) (m : ℕ), z * algebraMap A _ (a ^ m) = algebraMap A _ u) →
      (∃ (v : A) (n : ℕ), z * algebraMap A _ (b ^ n) = algebraMap A _ v) →
      ∃ t : A, z = algebraMap A _ t

end bounded_height_framework.gaussian_theta_transformations.admissible_family_coefficient_space
