module
public import Proofs.bivariate_counting_estimate

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

def discriminant_factorization_property_weierstrass_curve_modular_arithmetic : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 →
    large_prime_factor_product A B * reduced_resultant A B = (elliptic_curve_discriminant A B).natAbs ∧
    ∀ p : ℕ, p.Prime → (reduced_resultant A B).factorization p = adjusted_exponent_weierstrass_curve_modular_arithmetic p A B ∧
      adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + correction_exponent_weierstrass_curve_modular_arithmetic p A B = disc_val_at_p p A B ∧
      (large_prime_factor_product A B).factorization p = correction_exponent_weierstrass_curve_modular_arithmetic p A B ∧
      (5 ≤ p → (is_special_prime_weierstrass_curve_modular_arithmetic p A B ↔ 1 ≤ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B))

def coefficient_bounded_property : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ), |global_sign n A B| ≤ 1 ∧
    (1 ≤ n → 0 < global_weight f n A B ∧ global_weight f n A B ≤ n)

def p_adic_congruence_property : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, stable_mod_p_for_p_2_3 f → ∀ p : ℕ, p.Prime → ∀ e : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)] → B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)] →
      local_sign p e A B = local_sign p e A' B' ∧
      (local_sign p e A B ≠ 0 → local_weight_weierstrass_curve_modular_arithmetic f p e A B = local_weight_weierstrass_curve_modular_arithmetic f p e A' B')

def modular_congruence_property : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, stable_mod_p_for_p_2_3 f → ∀ n : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (n : ℤ) ^ 6] → B ≡ B' [ZMOD (n : ℤ) ^ 6] →
      global_sign n A B = global_sign n A' B' ∧
      (global_sign n A B ≠ 0 → global_weight f n A B = global_weight f n A' B')

def p_adic_implies_modular : Prop := p_adic_congruence_property → modular_congruence_property

def divisor_count_bound_property_weierstrass_curve_modular_arithmetic : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → global_sign n A B ≠ 0 → n ∣ 36 * (elliptic_curve_discriminant A B).natAbs ^ 3) ∧
    ((36 * (elliptic_curve_discriminant A B).natAbs ^ 3).divisors.filter fun n => global_sign n A B ≠ 0).card ≤
      9 * 3 ^ (large_prime_factor_product A B).primeFactors.card

def factorization_implies_divisor_bound : Prop := discriminant_factorization_property_weierstrass_curve_modular_arithmetic → divisor_sum_euler_product → divisor_count_bound_property_weierstrass_curve_modular_arithmetic

def divisor_sum_identity : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ), elliptic_curve_discriminant A B ≠ 0 → ∀ φ : ℝ → ℝ,
    ∑ n ∈ (36 * (elliptic_curve_discriminant A B).natAbs ^ 3).divisors,
        (global_sign n A B : ℝ) * φ (global_weight f n A B) =
      indicator_prop (no_high_power_divisibility A B) *
        φ (((|elliptic_curve_discriminant A B| : ℤ) : ℝ) / product_of_powers_times_opaque f A B)

def factorization_implies_divisor_sum : Prop := discriminant_factorization_property_weierstrass_curve_modular_arithmetic → divisor_sum_euler_product → divisor_sum_identity

def approximation_error_bound_weierstrass_curve_modular_arithmetic : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ Y → ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 →
    |indicator_prop (no_high_power_divisibility A B ∧ (product_of_powers_times_opaque f A B : ℝ) ≤ X) -
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, weighted_indicator f X n A B| ≤
      indicator_prop (representability_condition_weierstrass_curve_modular_arithmetic f X Y A B) * (9 * 3 ^ (large_prime_factor_product A B).primeFactors.card)

def divisor_sum_implies_approximation : Prop :=
  divisor_sum_identity → divisor_count_bound_property_weierstrass_curve_modular_arithmetic → coefficient_bounded_property → approximation_error_bound_weierstrass_curve_modular_arithmetic

def discriminant_scaling_decomposition : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧
    B = (d : ℤ) ^ 6 * B' ∧ no_high_power_divisibility A' B'

def scaled_divisibility_and_bound : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (d : ℕ) (A' B' : ℤ), 1 ≤ d → no_high_power_divisibility A' B' →
    elliptic_curve_discriminant A' B' ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      global_sign n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 →
      n ∣ 36 * d * reduced_resultant A' B' ^ 3 ∧
      global_weight f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤ reduced_resultant A' B'

def hypothesis_implies_scaled_bound_weierstrass_curve_modular_arithmetic_2 : Prop := discriminant_factorization_property_weierstrass_curve_modular_arithmetic → scaled_divisibility_and_bound

def pair_decomposition_property : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, representability_condition_weierstrass_curve_modular_arithmetic f X Y A B →
    ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧
      no_high_power_divisibility A' B' ∧ elliptic_curve_discriminant A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * large_prime_factor_product A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (reduced_resultant A' B' : ℝ) ^ 3 ∧
      (large_prime_factor_product A B).primeFactors.card ≤
        (d * large_prime_factor_product A' B').primeFactors.card

def full_decomposition_chain : Prop :=
  discriminant_scaling_decomposition → scaled_divisibility_and_bound → discriminant_factorization_property_weierstrass_curve_modular_arithmetic → pair_decomposition_property

def counting_bound_with_error (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X T : ℝ, 1 ≤ X → 0 < T → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, no_high_power_divisibility q.1 q.2 ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      (large_prime_factor_product q.1 q.2 : ℝ) ≤ X ∧ T < reduced_resultant q.1 q.2) →
    (S.card : ℝ) ≤ cubic_tower_bound n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      2 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12)

def counting_bound_under_hypotheses : Prop :=
  discriminant_factorization_property_weierstrass_curve_modular_arithmetic → lattice_point_count_bound_abc_discriminant_gcd → ∀ C₁ C₂ : ℕ → ℕ, cardinality_bound_with_z_parameter C₁ → cardinality_bound_nonzero_norm_exponent C₂ →
    counting_bound_with_error C₁ C₂

def restricted_counting_bound (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, representability_condition_weierstrass_curve_modular_arithmetic f X Y q.1 q.2) →
    (S.card : ℝ) ≤
      weighted_count_bound C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def decomposition_implies_restricted_bound : Prop :=
  pair_decomposition_property → ∀ C₁ C₂ : ℕ → ℕ, counting_bound_with_error C₁ C₂ → restricted_counting_bound C₁ C₂

def prime_power_bound_weierstrass_curve_modular_arithmetic : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, representability_condition_weierstrass_curve_modular_arithmetic f X Y A B →
    (3 : ℝ) ^ (large_prime_factor_product A B).primeFactors.card ≤
      (tower_2_pow n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1))

def decomposition_implies_prime_bound : Prop := pair_decomposition_property → prime_power_of_two_subexponential_abc_discriminant_gcd_3 → prime_power_bound_weierstrass_curve_modular_arithmetic

def cubic_condition_counting_bound (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, no_high_power_divisibility q.1 q.2 ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      (large_prime_factor_product q.1 q.2 : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ (cubic_tower_bound n + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def cubic_counting_under_hypothesis : Prop := lattice_point_count_bound_abc_discriminant_gcd → ∀ C : ℕ → ℕ, cardinality_bound_with_z_parameter C → cubic_condition_counting_bound C

def sum_asymptotic_formula : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, stable_mod_p_for_p_2_3 f → ∀ (n : ℕ) (X : ℝ), 1 ≤ n → (n : ℝ) ≤ X →
    ∀ U : Finset (ℤ × ℤ),
      (∀ q ∈ U, elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      (∀ q : ℤ × ℤ, elliptic_curve_discriminant q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
        ((|elliptic_curve_discriminant q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U) →
      |∑ q ∈ U, weighted_indicator f X n q.1 q.2 - archimedean_constant * counting_function_weierstrass_curve_modular_arithmetic f n * X ^ ((5 : ℝ) / 6)| ≤
        48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3)

def sum_formula_under_hypotheses : Prop := lattice_point_existence_valuation_height_bounds_5 → modular_congruence_property → coefficient_bounded_property → sum_asymptotic_formula

def cardinality_asymptotic_formula (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, stable_mod_p_for_p_2_3 f → ∀ (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X →
    ∀ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ q ∈ counting_set_with_f_bound f X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      |(S.card : ℝ) -
          archimedean_constant * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, counting_function_weierstrass_curve_modular_arithmetic f m) * X ^ ((5 : ℝ) / 6)| ≤
        48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) + 9 * (tower_2_pow n : ℝ) ^ 2 * weighted_count_bound C₁ C₂ n *
          X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def cardinality_formula_under_hypotheses : Prop :=
  approximation_error_bound_weierstrass_curve_modular_arithmetic → sum_asymptotic_formula → set_finiteness → prime_power_bound_weierstrass_curve_modular_arithmetic →
    ∀ C₁ C₂ : ℕ → ℕ, restricted_counting_bound C₁ C₂ → cardinality_asymptotic_formula C₁ C₂

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
