module
public import Proofs.elliptic_valuation_bounds_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.elliptic_curve_height_bounds_2.diophantine_approximation_main_7

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module

def divisibility_from_valuation_conditions : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → valuation_height_bounds_4.four_root_symmetric_relations (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → 0 < valuation_height_bounds_4.local_deficiency v (t i - t j) →
        0 < valuation_height_bounds_4.local_deficiency v (t j - t k) → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∧
      (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        0 < valuation_height_bounds_4.local_deficiency v (t i - t j) → 0 < valuation_height_bounds_4.local_deficiency v (t k - t l) →
          (p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2)

def conditional_divisibility_from_valuation : Prop := valuation_height_bounds_4.four_point_difference_identities → divisibility_from_valuation_conditions

def discriminant_divisibility_by_prime : Prop :=
  ∀ (a b x y : ℤ) (p : ℕ), p.Prime → y ^ 2 = x ^ 3 + a * x + b →
    ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∨ ((p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2) →
      (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2

def unique_pair_valuation_equals_prime : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → valuation_height_bounds_4.four_root_symmetric_relations (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 → (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 →
    ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 →
      ∃ j k : Fin 4, j ≠ k ∧ 2 * valuation_height_bounds_4.local_deficiency v (t j - t k) = valuation_height_bounds_4.local_deficiency v (p : F) ∧
        ∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
          valuation_height_bounds_4.local_deficiency v (t j' - t k') = 0

def main_chain_to_unique_pair : Prop :=
  valuation_height_bounds_4.four_point_difference_identities → injective_parametrization_of_elliptic_curve → divisibility_from_valuation_conditions → discriminant_divisibility_by_prime → valuation_factors_through_rational_prime →
    unique_pair_valuation_equals_prime

def valuation_prime_factorization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ), p.Prime →
    v.valuation F (p : F) < 1 →
      valuation_height_bounds_4.local_deficiency v (p : F) =
        v.asIdeal.ramificationIdx ℤ

def ramification_index_bounded_by_inertia : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ),
    p.Prime → v.valuation F (p : F) < 1 →
      v.asIdeal.ramificationIdx ℤ ≤
        Nat.card {σ : F ≃ₐ[ℚ] F // ∀ z : 𝓞 F, v.valuation F (σ (z : F) - z) < 1}

def valuation_of_prime_bounded_by_two : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → valuation_height_bounds_4.four_root_symmetric_relations (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → v.valuation F (p : F) < 1 → j ≠ k →
    (∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
      valuation_height_bounds_4.local_deficiency v (t j' - t k') = 0) →
      valuation_height_bounds_4.local_deficiency v (p : F) ≤ 2

def chain_to_valuation_bound_elliptic_valuation_ramification_chain : Prop :=
  valuation_height_bounds_4.four_point_difference_identities → valuation_prime_factorization → ramification_index_bounded_by_inertia → valuation_of_prime_bounded_by_two

def chain_to_local_valuation_elliptic_condition : Prop :=
  valuation_height_bounds_4.four_point_difference_identities → injective_parametrization_of_elliptic_curve → unique_pair_valuation_equals_prime → valuation_of_prime_bounded_by_two → valuation_height_bounds_4.local_valuation_elliptic_condition

end bounded_height_framework.elliptic_curve_height_bounds_2.diophantine_approximation_main_7
