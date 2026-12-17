module
public import Proofs.elliptic_height_bounds
public import Proofs.valuation_height_implication

@[expose] public section

namespace valuation_height_bounds_4

open Real

def log_norm_quartic_bound (C : ℝ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
    |Real.log ‖duplication_map A B v‖ - 4 * Real.log ‖v‖| ≤ C * log_height_bound_valuation_height_bounds_5_3 A B

def determinant_log_bound_valuation_height_bounds_5_2 (C : ℝ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((evaluation_matrix_valuation_height_bounds_5 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(duplication_map A B)^[m] (v b)‖ +
          3 * j * C * log_height_bound_valuation_height_bounds_5_3 A B)

def prime_sum_height_inequality (C : ℝ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ j : ℕ, 1 ≤ j →
    ∀ P : (Fin j → Fin 4) → elliptic_curve_points_type A B, (∀ b, P b ≠ 0) →
      Function.Injective (fun b ↦ (P b).xRep) →
      ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ elliptic_curve_discriminant A B ∧
          ∀ b (i : ℕ), ¬ bad_reduction_at_p p ((2 ^ i) • P b)) →
        ((4 ^ (j - 1) : ℝ) * (4 ^ (j - 1) - 1) / 2) * ∑ p ∈ T, Real.log p ≤
          ((4 ^ j : ℝ) - 1) * ∑ b, canonical_height_valuation_height_bounds_5_3 (P b) + C * 4 ^ j * j * log_height_bound_valuation_height_bounds_5_3 A B

def discriminant_log_lower_bound (C : ℝ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    log_height_bound_valuation_height_bounds_5_3 A B / 20 - C ≤ ∑ p ∈ small_large_primes_of_discriminant A B, Real.log p

def non_finite_order_height_lower_bound (c J₀ : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → J₀ ≤ log_height_bound_valuation_height_bounds_5_3 A B →
    ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P → c * log_height_bound_valuation_height_bounds_5_3 A B ≤ canonical_height_valuation_height_bounds_5_3 P

def bounded_add_order (H : ℕ) : ℕ := (exponential_in_H (1 + base_exponent_eight * H) + 1) ^ 2

def height_reciprocal_lower_bound (g : ℕ → ℕ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ H : ℕ, log_height_bound_valuation_height_bounds_5_3 A B ≤ H →
    ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P → 1 / (g H : ℝ) ≤ canonical_height_valuation_height_bounds_5_3 P

def bounded_add_order_prop (N : ℕ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    ∀ P : elliptic_curve_points_type A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def weierstrass_curve_discriminant_bound (C : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ∃ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 ∧ no_high_power_divisibility A B ∧
      Real.log |(W.Δ : ℝ)| ≤ Real.log |(elliptic_curve_discriminant A B : ℝ)| + C ∧
      ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ elliptic_curve_points_type A B, ∃ a b : ℚ, a ≠ 0 ∧
        ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
          (h' : (weierstrass_curve_from_int A B).toAffine.Nonsingular (a * x + b) y'),
          e (.some x y h) = .some (a * x + b) y' h'

def log_norm_bound_at_specific_C : Prop := log_norm_quartic_bound base_exponent_fifteen

def main_implication_chain_1_valuation_height_bounds_5_2 : Prop :=
  canonical_height_convergence → doubling_proportional_to_map → duplication_gcd_divisibility → log_norm_quartic_bound base_exponent_fifteen →
    height_approximation_bound_valuation_height_bounds_5 base_exponent_eight

def log_norm_implies_determinant_bound_2 : Prop :=
  log_norm_quartic_bound base_exponent_fifteen → duplication_gcd_divisibility → determinant_log_bound_valuation_height_bounds_5_2 base_exponent_fifteen

def main_implication_chain_2_valuation_height_bounds_5_2 : Prop :=
  canonical_height_convergence → doubling_proportional_to_map → duplication_gcd_divisibility → determinant_log_bound_valuation_height_bounds_5_2 base_exponent_fifteen →
    padic_val_sum_inequality → evaluation_matrix_nonsingular → determinant_divisibility_bound_valuation_height_bounds_5 → no_common_factor_at_bad_prime_valuation_height_bounds_5_2 →
      prime_sum_height_inequality derived_exponent

def discriminant_bound_from_K : Prop :=
  ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → discriminant_log_lower_bound (linear_in_K K)

def non_torsion_height_bound_from_K : Prop :=
  ∀ K : ℕ, height_quadratic_homogeneity → prime_sum_height_inequality derived_exponent → factorial_smoothing_not_bad → twelve_smoothing_not_bad →
    discriminant_log_lower_bound (linear_in_K K) →
      non_finite_order_height_lower_bound (1 / (scaled_sum_bound_valuation_height_bounds_5 : ℝ)) (multiplicity_bound_valuation_height_bounds_5 K)

def bounded_height_point_count : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ H : ℕ, ∀ s : Finset (elliptic_curve_points_type A B),
    (∀ P ∈ s, P.naiveHeight ≤ H) → s.card ≤ exponential_in_H H

def height_reciprocal_bound_conclusion_proposition : Prop :=
  height_approximation_bound_valuation_height_bounds_5 base_exponent_eight → height_quadratic_homogeneity → bounded_height_point_count →
    height_reciprocal_lower_bound bounded_add_order

def conclusion_prop_a : Prop :=
  ∀ K : ℕ, non_finite_order_height_lower_bound (1 / (scaled_sum_bound_valuation_height_bounds_5 : ℝ)) (multiplicity_bound_valuation_height_bounds_5 K) →
    height_reciprocal_lower_bound bounded_add_order → canonical_height_lower_bound_valuation_height_bounds_5_2 (bound_function_1 K)

def conclusion_prop_b : Prop :=
  ∀ K : ℕ, height_torsion_characterization → height_approximation_bound_valuation_height_bounds_5 base_exponent_eight → prime_sum_height_inequality derived_exponent →
    bad_reduction_sum_nondegenerate → factorial_smoothing_not_bad → twelve_smoothing_not_bad →
      discriminant_log_lower_bound (linear_in_K K) → bounded_height_point_count →
        bounded_add_order_prop (combined_bound_valuation_height_bounds_5_3 K)

def conclusion_prop_c : Prop :=
  ∀ N : ℕ, group_iso_under_scaling → exists_minimal_form → bounded_add_order_prop N →
    torsion_order_bounded N

def conclusion_prop_d : Prop :=
  ∀ N : ℕ, doubling_proportional_to_map → torsion_order_bounded N →
    torsion_subgroup_bounded (2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1)

def conclusion_prop_e : Prop :=
  ∀ c D τ : ℕ, elliptic_curve_height_bound_property c → canonical_height_lower_bound_valuation_height_bounds_5_2 (1 / (D : ℝ)) →
    height_approximation_bound_valuation_height_bounds_5 base_exponent_eight → height_parallelogram_law → height_quadratic_homogeneity →
      torsion_subgroup_bounded τ →
        mordell_finitely_generated_bound (max (4 * (c + base_exponent_eight) * D + 1) (τ ^ 2))

def conclusion_prop_f : Prop :=
  ∀ c : ℝ, canonical_height_lower_bound_valuation_height_bounds_5_2 c → log_discriminant_height_bound_valuation_height_bounds_5 (c / 6)

def conclusion_prop_g : Prop :=
  bounded_sixth_power_divisor → variable_change_additive_map_valuation_height_bounds_5_3 → weierstrass_curve_discriminant_bound (12 * Real.log 36)

def conclusion_prop_h : Prop :=
  ∀ c : ℝ, canonical_height_lower_bound_valuation_height_bounds_5_2 c → weierstrass_curve_discriminant_bound (12 * Real.log 36) → height_axioms_bundle →
    height_shift_bounded → canonical_height_lower_bound_property (c / 78)

end valuation_height_bounds_4
