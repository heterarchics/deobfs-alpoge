module
public import Proofs.integral_covering_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.extended_scheme_height_properties
open MvPolynomial

def factorization_existence_property : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (ξ : ℕ → K) (W : MvPolynomial ℕ ℤ),
  W ∈ supported ℤ (Set.Iio (a + n + 1)) → aeval ξ W = 0 →
    (∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ξ f = 0 → W ∣ f) →
    (∀ κ : K, ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio (a + n)) ∧ p ∈ supported ℤ (Set.Iio (a + n + 1)) ∧
      aeval ξ D ≠ 0 ∧ aeval ξ D * κ = aeval ξ p) →
    ∀ (J : ℕ) (A : Fin J → tale_chart_data (fun i : Fin a => ξ i) n), integral_covering_property A →
      ∃ P : problem_type, P.1.val X = W ∧ P.check a (a + n) = true

def property_implies_factorization_def : Prop := eval_ring_homomorphism_properties → factorization_existence_property

def factorization_implies_property_def : Prop := factorization_existence_property → implication_to_kahler_differential_scheme_theory

end bounded_height_framework.V.extended_scheme_height_properties
