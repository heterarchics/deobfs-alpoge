module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds MeasureTheory

def elliptic_curve_discriminant (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

def no_high_power_divisibility (A B : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def large_prime_factor_product (A B : ℤ) : ℕ :=
  ∏ p ∈ (elliptic_curve_discriminant A B).natAbs.primeFactors with 5 ≤ p, if (p : ℤ) ∣ A then p ^ 2 else p

def max_cubic_quadratic (A B : ℤ) : ℕ := max (A.natAbs ^ 3) (B.natAbs ^ 2)

def discriminant_gcd (A B : ℤ) : ℕ := Nat.gcd (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)

def reduced_a_invariant (A B : ℤ) : ℤ := 4 * A ^ 3 / (discriminant_gcd A B : ℤ)

def reduced_b_invariant (A B : ℤ) : ℤ := 27 * B ^ 2 / (discriminant_gcd A B : ℤ)

def sum_reduced_invariants (A B : ℤ) : ℤ := reduced_a_invariant A B + reduced_b_invariant A B

def reduced_invariant_pair (A B : ℤ) : ℕ × ℕ :=
  if 0 < reduced_a_invariant A B then ((reduced_a_invariant A B).natAbs, (reduced_b_invariant A B).natAbs)
  else if 0 < sum_reduced_invariants A B then ((sum_reduced_invariants A B).natAbs, (reduced_a_invariant A B).natAbs)
  else ((reduced_b_invariant A B).natAbs, (sum_reduced_invariants A B).natAbs)

def coprime_large_prime_product (A B : ℤ) : ℕ :=
  ∏ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors with
    (5 : ℕ) ≤ p ∧ ¬ ((p : ℕ) : ℤ) ∣ reduced_a_invariant A B * reduced_b_invariant A B * sum_reduced_invariants A B, p

def scaled_resultant_ratio (A B : ℤ) : ℚ := ((6912 * A ^ 3 : ℤ) : ℚ) / (elliptic_curve_discriminant A B : ℚ)

def max_numerator_denominator (A B : ℤ) : ℕ := max (scaled_resultant_ratio A B).num.natAbs (scaled_resultant_ratio A B).den

def integer_point_in_box (X Z : ℝ) (A B : ℤ) : Prop :=
  no_high_power_divisibility A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ elliptic_curve_discriminant A B ≠ 0 ∧
    (large_prime_factor_product A B : ℝ) ≤ X ∧ Z ≤ (max_cubic_quadratic A B : ℝ)

def signed_discriminant_region (σ : ℤ) (X : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ∧ (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ≤ X}

def bounded_discriminant_region (σ : ℤ) (X Z : ℝ) : Set (ℝ × ℝ) := {p | p ∈ signed_discriminant_region σ X ∧ |p.1| ^ 3 ≤ Z}

noncomputable def unit_discriminant_volume (σ : ℤ) : ℝ := (volume (signed_discriminant_region σ 1)).toReal

noncomputable def fiber_discriminant_volume (σ : ℤ) (X a : ℝ) : ℝ :=
  (volume {b : ℝ | (a, b) ∈ signed_discriminant_region σ X}).toReal

noncomputable def zeta_sum_10 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 10

def integer_discriminant_set (σ : ℤ) (X Z : ℝ) : Set (ℤ × ℤ) :=
  {q | 0 < σ * elliptic_curve_discriminant q.1 q.2 ∧ ((σ * elliptic_curve_discriminant q.1 q.2 : ℤ) : ℝ) ≤ X ∧
    ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z}

def approximation_property_K (K : ℕ → ℕ) : Prop := ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)

def counting_bound_C (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (radical_diophantine_approximation_height_bounds (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C n * Y * X ^ (1 / ((n : ℝ) + 1))

def counting_bound_arbitrary_exponent : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (radical_diophantine_approximation_height_bounds (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C * Y * X ^ η

def constant_2_12_3_14 : ℕ := 2 ^ 12 * 3 ^ 14

def tower_2_pow (n : ℕ) : ℕ := 2 ^ 2 ^ (n + 1)

def threshold_K (K : ℕ → ℕ) : ℕ := max 2 (K 34 ^ 7 * (31 * constant_2_12_3_14) ^ 8)

def composite_bound_n (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  36 * constant_2_12_3_14 * tower_2_pow (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79)) *
    threshold_K K

def amplified_bound_n (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  composite_bound_n K C n * (1 + constant_2_12_3_14 * threshold_K K + 36 * (n + 1))

def cubic_tower_bound (n : ℕ) : ℕ := 104 * tower_2_pow (3 * n + 2) ^ 3

def bound_with_offset (C : ℕ → ℕ) (n : ℕ) : ℕ := cubic_tower_bound n + 9 + C n

def sum_of_two_params (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 5 * (C₁ n + C₂ n)

def constant_plus_param (C : ℕ → ℕ) (n : ℕ) : ℕ := 1044 + C n

end valuation_height_bounds_4.abc_discriminant_gcd
