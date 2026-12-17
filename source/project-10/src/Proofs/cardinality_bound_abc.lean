module
public import Proofs.elliptic_curve_discriminant

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds

def cardinality_bound_with_z_parameter (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, integer_point_in_box X Z q.1 q.2) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def card_bound_epsilon_z : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, integer_point_in_box X Z q.1 q.2) → (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def card_bound_derived_from_k_and_c : Prop :=
  ∀ K C : ℕ → ℕ, approximation_property_K K → counting_bound_C C → cardinality_bound_with_z_parameter (amplified_bound_n K C)

def epsilon_bound_implication_z_version : Prop := abc_conjecture → counting_bound_arbitrary_exponent → card_bound_epsilon_z

def cardinality_bound_nonzero_norm_exponent (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, no_high_power_divisibility q.1 q.2 ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      (large_prime_factor_product q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))

def height_bound_conjectures : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, no_high_power_divisibility q.1 q.2 ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      (large_prime_factor_product q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C * X ^ ((5 : ℝ) / 6 + ε)

def nonzero_bound_derived_from_k_and_c : Prop :=
  ∀ K C : ℕ → ℕ, approximation_property_K K → counting_bound_C C → cardinality_bound_nonzero_norm_exponent (bound_with_offset (amplified_bound_n K C))

def epsilon_bound_implication_nonzero_version : Prop := abc_conjecture → counting_bound_arbitrary_exponent → height_bound_conjectures

def card_bound_nonzero_with_z (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, no_high_power_divisibility q.1 q.2 ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      (large_prime_factor_product q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (max_numerator_denominator q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def card_bound_epsilon_nonzero_z : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, no_high_power_divisibility q.1 q.2 ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      (large_prime_factor_product q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (max_numerator_denominator q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def nonzero_z_bound_from_kc : Prop :=
  ∀ K C : ℕ → ℕ, approximation_property_K K → counting_bound_C C →
    card_bound_nonzero_with_z (sum_of_two_params (amplified_bound_n K C) (bound_with_offset (amplified_bound_n K C)))

def epsilon_bound_implication_nonzero_z_abc_discriminant_gcd_3 : Prop := abc_conjecture → counting_bound_arbitrary_exponent → card_bound_epsilon_nonzero_z

def signed_card_asymptotic (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∃ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ no_high_power_divisibility q.1 q.2 ∧ 0 < σ * elliptic_curve_discriminant q.1 q.2 ∧
      ((σ * elliptic_curve_discriminant q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
    |(S.card : ℝ) - unit_discriminant_volume σ / zeta_sum_10 * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def counting_lattice_points_with_error_bound : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    ∃ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ no_high_power_divisibility q.1 q.2 ∧ 0 < σ * elliptic_curve_discriminant q.1 q.2 ∧
        ((σ * elliptic_curve_discriminant q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
      |(S.card : ℝ) - unit_discriminant_volume σ / zeta_sum_10 * X ^ ((5 : ℝ) / 6)| ≤ C * X ^ ((2 : ℝ) / 3 + ε)

def composite_diophantine_approximation_property_abc_discriminant_gcd_3 : Prop :=
  ∀ K C : ℕ → ℕ, approximation_property_K K → counting_bound_C C → signed_card_asymptotic (constant_plus_param (amplified_bound_n K C))

def implies_counting_lattice_points_abc_discriminant_gcd_3 : Prop := abc_conjecture → counting_bound_arbitrary_exponent → counting_lattice_points_with_error_bound

end valuation_height_bounds_4.abc_discriminant_gcd
