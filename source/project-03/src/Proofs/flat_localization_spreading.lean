module
public import Mathlib

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.admissible_family_coefficient_space

open TensorProduct

def flat_localization_away_exists : Prop :=
  ∀ (D R : Type) [CommRing D] [IsDomain D] [CommRing R] [Algebra D R] [Algebra.FiniteType D R],
    ∃ a : D, a ≠ 0 ∧ Module.Flat D (Localization.Away (algebraMap D R a))

def nonzero_divisor_spreading : Prop :=
  ∀ (D R : Type) [CommRing D] [IsDomain D] [CommRing R] [Algebra D R] [Algebra.FiniteType D R]
    (g : R), g ∈ nonZeroDivisors R → ∃ a : D, a ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F],
      IsUnit (algebraMap D F a) → (1 : F) ⊗ₜ[D] g ∈ nonZeroDivisors (F ⊗[D] R)

def weakly_regular_spreading : Prop :=
  ∀ (D R : Type) [CommRing D] [IsDomain D] [CommRing R] [Algebra D R] [Algebra.FiniteType D R]
    (int_to_zmod_reduction : List R), RingTheory.Sequence.IsWeaklyRegular R int_to_zmod_reduction →
    ∃ a : D, a ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F], IsUnit (algebraMap D F a) →
      RingTheory.Sequence.IsWeaklyRegular (F ⊗[D] R) (int_to_zmod_reduction.map fun r => (1 : F) ⊗ₜ[D] r)

def smul_regular_spreading : Prop :=
  ∀ (D K A : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [CommRing A] [Algebra D A] [Algebra.FiniteType D A]
    [Module.IsTorsionFree D A] (a b : A),
    IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] a) → IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] b) →
    IsSMulRegular ((K ⊗[D] A) ⧸ Ideal.span {(1 : K) ⊗ₜ[D] a}) ((1 : K) ⊗ₜ[D] b) →
    ∃ f : D, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F], IsUnit (algebraMap D F f) →
      IsSMulRegular (F ⊗[D] A) ((1 : F) ⊗ₜ[D] a) ∧ IsSMulRegular (F ⊗[D] A) ((1 : F) ⊗ₜ[D] b) ∧
        IsSMulRegular ((F ⊗[D] A) ⧸ Ideal.span {(1 : F) ⊗ₜ[D] a}) ((1 : F) ⊗ₜ[D] b)

def combined_spreading_implication_integral_closure_weighted_homogeneous_3 : Prop :=
  flat_localization_away_exists → nonzero_divisor_spreading → weakly_regular_spreading → smul_regular_spreading

def integral_closure_localization_criterion_integral_closure_weighted_homogeneous_3 : Prop :=
  ∀ (D K A : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [CommRing A] [Algebra D A] [Algebra.FiniteType D A]
    [Module.IsTorsionFree D A] (a b : A),
    IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] a) → IsSMulRegular (K ⊗[D] A) ((1 : K) ⊗ₜ[D] b) →
    IsSMulRegular ((K ⊗[D] A) ⧸ Ideal.span {(1 : K) ⊗ₜ[D] a}) ((1 : K) ⊗ₜ[D] b) →
    ∃ f : D, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra D F], IsUnit (algebraMap D F f) →
      ∀ z : Localization.Away ((1 : F) ⊗ₜ[D] a * (1 : F) ⊗ₜ[D] b),
        (∃ (u : F ⊗[D] A) (m : ℕ),
          z * algebraMap (F ⊗[D] A) _ (((1 : F) ⊗ₜ[D] a) ^ m) = algebraMap (F ⊗[D] A) _ u) →
        (∃ (v : F ⊗[D] A) (n : ℕ),
          z * algebraMap (F ⊗[D] A) _ (((1 : F) ⊗ₜ[D] b) ^ n) = algebraMap (F ⊗[D] A) _ v) →
        ∃ t : F ⊗[D] A, z = algebraMap (F ⊗[D] A) _ t

end bounded_height_framework.gaussian_theta_transformations.admissible_family_coefficient_space
