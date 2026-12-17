module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

def linear_formula_36m40 (m : ℕ) : ℕ := 36 * m + 40

def linear_formula_3m7 (m : ℕ) : ℕ := 3 * m + 7

def cubic_diophantine_bound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C m * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + 1 / ((m : ℝ) + 1))

def max_triple_bound (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 → no_high_power_divisibility x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C m * (discriminant_radical_bound_valuation_height_bounds_5 x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def weierstrass_max_coefficient_bound_valuation_height_bounds_5 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → minimal_discriminant W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      C m * (curve_radical_bound W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def weierstrass_discriminant_bound_valuation_height_bounds_5 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → minimal_discriminant W →
    (|W.Δ| : ℝ) ≤ C m * (curve_radical_bound W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def weierstrass_coefficient_bounding_function_valuation_height_bounds_5 (B : ℕ → ℕ) : Prop :=
  ∀ (X : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → minimal_discriminant W → curve_radical_bound W ≤ X →
    W.c₄.natAbs ≤ B X ∧ W.c₆.natAbs ≤ B X ∧ W.Δ.natAbs ≤ B X

def weierstrass_log_height_bound_valuation_height_bounds_5 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → minimal_discriminant W →
    integral_height_integer_curve W ≤ (1 / 2 + 1 / ((m : ℝ) + 1)) * log (curve_radical_bound W) + C m

def weierstrass_period_lower_bound_valuation_height_bounds_5 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → minimal_discriminant W →
    (curve_radical_bound W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤
        C m * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) ∧
      ∀ L : PeriodPair, period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
        (curve_radical_bound W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤ C m * ‖ω‖

def weierstrass_prime_factor_count_bound_valuation_height_bounds_5 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → minimal_discriminant W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C m * (curve_radical_bound W : ℝ) ^ (1 / ((m : ℝ) + 1))

def faltings_height_bound_A (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naive_height W ≤
        (6 + 1 / ((m : ℝ) + 1)) * conductor_height_valuation_height_bounds_5 W + A d m * (1 + log |(discr F : ℝ)|)

def conductor_height_bound_A (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (j_invariant_variant W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * conductor_height_valuation_height_bounds_5 W + A d m * (1 + log |(discr F : ℝ)|)

def faltings_height_bound_C (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naive_height W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (conductor_height_valuation_height_bounds_5 W + log |(discr F : ℝ)| / d) + C d m

def conductor_height_bound_C (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (j_invariant_variant W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (conductor_height_valuation_height_bounds_5 W + log |(discr F : ℝ)| / d) + C d m

def minimal_discriminant_height_bound_A (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltings_height_valuation_height_bounds_5_3 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * conductor_height_valuation_height_bounds_5 W + A d m * (1 + log |(discr F : ℝ)|)

def minimal_discriminant_height_bound_C (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltings_height_valuation_height_bounds_5_3 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (conductor_height_valuation_height_bounds_5 W + log |(discr F : ℝ)| / d) + C d m

def szpiro_height_bound_with_log_discriminant_coefficient (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltings_height_valuation_height_bounds_5_2 W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * conductor_height_valuation_height_bounds_5 W + A d m * (1 + log |(discr F : ℝ)|)

def szpiro_height_bound_with_normalized_discriminant_term (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      faltings_height_valuation_height_bounds_5_2 W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * (conductor_height_valuation_height_bounds_5 W + log |(discr F : ℝ)| / d) + C d m

def conductor_height_finite_set_bound (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), W.Δ ≠ 0 →
      (∀ v ∉ S, reduction_level v W = 0) →
        ht (j_invariant_variant W) ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
          B d * (1 + log |(discr F : ℝ)|)

def cubic_bound_K (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (linear_formula_36m40 m)) 1 ^ 3

def septic_bound_K (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (linear_formula_36m40 m)) 1 ^ 7

def explicit_septic_bound_K (K : ℕ → ℕ) (m : ℕ) : ℕ := 6 ^ 12 * 36 ^ 7 * max (K (linear_formula_36m40 m)) 1 ^ 7

def scaled_septic_bound_K (K : ℕ → ℕ) (X : ℕ) : ℕ := explicit_septic_bound_K K 0 * X ^ 7

def linear_bound_K (K : ℕ → ℕ) (m : ℕ) : ℕ := 2 * max (K (linear_formula_3m7 m)) 1 + 8

def quadratic_bound_K (K : ℕ → ℕ) (m : ℕ) : ℕ := 3888 * max (K (linear_formula_3m7 m)) 1 ^ 2

def exponential_bound_K (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  (14 * m + 14) ^ 2 ^ (7 * m + 7) * explicit_septic_bound_K K 0

def helper_A_seven_times_plus_twelve (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * (A d (linear_formula_36m40 m) + 12)

def helper_C_seven_times_plus_seventy_two (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (linear_formula_36m40 m) + 72

def helper_A_two_times_plus_twelve (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * (A d (linear_formula_3m7 m) + 12)

def helper_C_two_times_plus_fifteen (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * C d (linear_formula_3m7 m) + 15

def helper_A_base_case (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := helper_A_seven_times_plus_twelve A d 0

end valuation_height_bounds_4
