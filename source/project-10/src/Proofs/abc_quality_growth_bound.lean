module
public import Proofs.cardinality_bound_abc

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds

def abc_quality_triple_properties : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → elliptic_curve_discriminant A B ≠ 0 →
    0 < (reduced_invariant_pair A B).1 ∧ 0 < (reduced_invariant_pair A B).2 ∧
    (reduced_invariant_pair A B).1.Coprime (reduced_invariant_pair A B).2 ∧
    ((reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2) * discriminant_gcd A B =
      max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (elliptic_curve_discriminant A B).natAbs ∧
    (reduced_invariant_pair A B).1 * (reduced_invariant_pair A B).2 * ((reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2) *
      discriminant_gcd A B ^ 3 = 4 * A.natAbs ^ 3 * (27 * B.natAbs ^ 2) * (elliptic_curve_discriminant A B).natAbs

def abc_quality_bound_nat : Prop :=
  ∀ A B : ℤ, no_high_power_divisibility A B → A ≠ 0 → B ≠ 0 → elliptic_curve_discriminant A B ≠ 0 →
    radical_diophantine_approximation_height_bounds ((reduced_invariant_pair A B).1 * (reduced_invariant_pair A B).2 * ((reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2)) *
        discriminant_gcd A B * coprime_large_prime_product A B ≤
      constant_2_12_3_14 * large_prime_factor_product A B * A.natAbs * B.natAbs

def abc_quality_triple_implies_nat_bound : Prop := abc_quality_triple_properties → abc_quality_bound_nat

def abc_quality_bound_real_and_sum : Prop :=
  ∀ A B : ℤ, no_high_power_divisibility A B → A ≠ 0 → B ≠ 0 → elliptic_curve_discriminant A B ≠ 0 →
    (radical_diophantine_approximation_height_bounds ((reduced_invariant_pair A B).1 * (reduced_invariant_pair A B).2 * ((reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2)) :
        ℝ) * coprime_large_prime_product A B ≤
      constant_2_12_3_14 * large_prime_factor_product A B * (((reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2 : ℕ) : ℝ) *
        (max_cubic_quadratic A B : ℝ) ^ (-(1 : ℝ) / 6) ∧
    (reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2 ≤ 31 * max_cubic_quadratic A B

def abc_triple_implies_real_bound_abc_discriminant_gcd_2 : Prop := abc_quality_triple_properties → abc_quality_bound_nat → abc_quality_bound_real_and_sum

def abc_growth_bound_via_K (K : ℕ → ℕ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ≤ L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6) →
    ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) ^ 7 * L ^ 8

def growth_bound_holds_for_all_valid_K : Prop := ∀ K : ℕ → ℕ, approximation_property_K K → abc_growth_bound_via_K K

def fibonacci_pair_multiplicity_bound : Prop :=
  ∀ (a b s : ℕ) (F : Finset (ℤ × ℤ)),
    (∀ q ∈ F, no_high_power_divisibility q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      reduced_invariant_pair q.1 q.2 = (a, b) ∧ coprime_large_prime_product q.1 q.2 = s) →
    F.card ≤ 6 * 2 ^ (6 * a * b * (a + b)).primeFactors.card

def abc_triple_implies_multiplicity_bound : Prop := abc_quality_triple_properties → fibonacci_pair_multiplicity_bound

def prime_power_of_two_subexponential_abc_discriminant_gcd_3 : Prop :=
  ∀ n m : ℕ, 1 ≤ m →
    (2 : ℝ) ^ m.primeFactors.card ≤ tower_2_pow n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def sieving_bound_with_K_C (K C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ s : ℕ, 1 ≤ s → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, integer_point_in_box X Z q.1 q.2 ∧ coprime_large_prime_product q.1 q.2 = s) →
    (S.card : ℝ) ≤
      composite_bound_n K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s

def counting_bound_implies_constant_bound : Prop :=
  abc_quality_bound_real_and_sum → fibonacci_pair_multiplicity_bound → prime_power_of_two_subexponential_abc_discriminant_gcd_3 → ∀ K C : ℕ → ℕ, approximation_property_K K →
    abc_growth_bound_via_K K → counting_bound_C C → sieving_bound_with_K_C K C

def constant_bound_implies_growth_property : Prop :=
  abc_quality_bound_real_and_sum → ∀ K C : ℕ → ℕ, abc_growth_bound_via_K K → sieving_bound_with_K_C K C →
    cardinality_bound_with_z_parameter (amplified_bound_n K C)

def lattice_point_count_bound_abc_discriminant_gcd : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, no_high_power_divisibility q.1 q.2 ∧ (q.1 = 0 ∨ q.2 = 0) ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      (large_prime_factor_product q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ cubic_tower_bound n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))

def implies_lattice_point_bound : Prop := prime_power_of_two_subexponential_abc_discriminant_gcd_3 → lattice_point_count_bound_abc_discriminant_gcd

def box_cardinality : Prop :=
  ∀ Z : ℝ, 1 ≤ Z → ∀ S : Finset (ℤ × ℤ), (∀ q ∈ S, (max_cubic_quadratic q.1 q.2 : ℝ) ≤ Z) →
    (S.card : ℝ) ≤ 9 * Z ^ ((5 : ℝ) / 6)

def combined_bounds_implies_property : Prop :=
  ∀ C : ℕ → ℕ, cardinality_bound_with_z_parameter C → lattice_point_count_bound_abc_discriminant_gcd → box_cardinality → cardinality_bound_nonzero_norm_exponent (bound_with_offset C)

def height_norm_inequality : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → max_numerator_denominator A B ≤ 6912 * max_cubic_quadratic A B

def combined_conditions_implies_final_property : Prop :=
  ∀ C₁ C₂ : ℕ → ℕ, cardinality_bound_with_z_parameter C₁ → cardinality_bound_nonzero_norm_exponent C₂ → height_norm_inequality →
    card_bound_nonzero_with_z (sum_of_two_params C₁ C₂)

def computability_of_derived_sequences_abc_discriminant_gcd_2 : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (amplified_bound_n K C) ∧ Computable (bound_with_offset (amplified_bound_n K C)) ∧
    Computable (sum_of_two_params (amplified_bound_n K C) (bound_with_offset (amplified_bound_n K C))) ∧
    Computable (constant_plus_param (amplified_bound_n K C))

end valuation_height_bounds_4.abc_discriminant_gcd
