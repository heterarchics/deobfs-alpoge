import Proofs.weighted_norm_adelic
import Proofs.derivation_wronskian
import Proofs.wronskian_height_approximation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.seminorm_approximation_pairings.finite_places_bijection
open NumberField Module diophantine_approximation_height_bounds Filter MvPolynomial

def good_curve_structure : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧
    ∀ x y : F, 0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧
    ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def derivation_extension_property_finite_places_bijection : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → multivariate_polynomial_homogeneous.derivation_logarithmic_matrix.independent_derivations_def κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def derivation_compatibility_under_embedding_finite_places_bijection : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (j : K₀ →+* K)
  (infinite_place_coefficient_data : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀)
  (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis infinite_place_coefficient_data T₀ → (∀ x ∈ infinite_place_coefficient_data, j x ∈ κ) →
    multivariate_polynomial_homogeneous.derivation_logarithmic_matrix.independent_derivations_def infinite_place_coefficient_data D₀ T₀ → multivariate_polynomial_homogeneous.derivation_logarithmic_matrix.independent_derivations_def κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def finite_places_bijection_primes : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = weighted_norm_adelic_transcendence_setup (some (e w)) x

open Classical in
def log_sum_decomposition_finite_places_bijection : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ),
  (∀ β k, u β k ≠ 0) → ∀ b : Option Nat.Primes → B, ∃ a b', bounded_height_framework.V.weighted_log_height j u a b' = ∑ᶠ w,
    (Real.log (weighted_norm_adelic_transcendence_setup w (j (b w))) - w.elim 0 fun q => if ∃ k,
        weighted_norm_adelic_transcendence_setup w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def main_implication_derivations : Prop := bounded_height_framework.V.derivation_logarithmic_matrix.derivation_vanishing_on_transcendence_basis → derivation_extension_property_finite_places_bijection ∧ derivation_compatibility_under_embedding_finite_places_bijection
def main_implication_log_decomposition : Prop := finite_places_bijection_primes → log_sum_decomposition_finite_places_bijection

end multivariate_polynomial_homogeneous.seminorm_approximation_pairings.finite_places_bijection
