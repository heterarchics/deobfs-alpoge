module
public import Proofs.lang_height_conjecture
public import Mathlib.Computability.Partrec

@[expose] public section

namespace valuation_height_bounds_4

open Real

def elliptic_curve_height_bound_valuation_height_bounds_5_6 (c : ℕ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def canonical_height_lower_bound_valuation_height_bounds_5_2 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P → c * log_height_bound_valuation_height_bounds_5_3 A B ≤ canonical_height_valuation_height_bounds_5_3 P

def torsion_subgroup_bounded (N : ℕ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ s : Finset (elliptic_curve_points_type A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def height_approximation_bound_valuation_height_bounds_5 (C₀ : ℝ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ P : elliptic_curve_points_type A B,
    |canonical_height_valuation_height_bounds_5_3 P - P.naiveHeight| ≤ C₀ * log_height_bound_valuation_height_bounds_5_3 A B

def mordell_finitely_generated_bound (C₀ : ℕ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    ∀ G : AddSubgroup (elliptic_curve_points_type A B), G.FG → ∀ s : Finset (elliptic_curve_points_type A B),
      (∀ P ∈ s, P ∈ G ∧ is_integer_point P) → s.card ≤ C₀ ^ (1 + Module.finrank ℤ G)

def log_discriminant_height_bound_valuation_height_bounds_5 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B →
    ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(elliptic_curve_discriminant A B : ℝ)| ≤ canonical_height_valuation_height_bounds_5_3 P

def torsion_order_bounded (N : ℕ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ P : elliptic_curve_points_type A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def canonical_height_lower_bound_property (c : ℝ) : Prop :=
  0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ canonical_height_valuation_height_bounds_5_2 P

def base_exponent_fifteen : ℕ := 15

def base_exponent_eight : ℕ := 8

def derived_exponent : ℕ := 26 + 3 * base_exponent_fifteen

def linear_in_K (K : ℕ) : ℕ := 7 * K + 160

def main_exponent : ℕ := 41 + 160 * derived_exponent

def euler_phi_value : ℕ := 4 ^ main_exponent * (4 ^ main_exponent - 1) / 2

def sum_of_squares_bound_valuation_height_bounds_5 : ℕ :=
  ∑ i ∈ Finset.range (4 ^ (main_exponent + 1)), ((i + 1) * (58).factorial) ^ 2

def scaled_sum_bound_valuation_height_bounds_5 : ℕ := 2 * (4 ^ (main_exponent + 1) - 1) * sum_of_squares_bound_valuation_height_bounds_5

def multiplicity_bound_valuation_height_bounds_5 (K : ℕ) : ℕ := 2 * euler_phi_value * linear_in_K K

def exponential_in_H (H : ℕ) : ℕ := 7 * 9 ^ H

def composite_bound_K (K : ℕ) : ℕ :=
  (exponential_in_H (1 + base_exponent_eight * multiplicity_bound_valuation_height_bounds_5 K) + 1) ^ 2 * (multiplicity_bound_valuation_height_bounds_5 K + 1)

def combined_bound_valuation_height_bounds_5_2 (K : ℕ) : ℕ := max scaled_sum_bound_valuation_height_bounds_5 (composite_bound_K K)

noncomputable def inverse_combined_bound (K : ℕ) : ℝ := 1 / (combined_bound_valuation_height_bounds_5_2 K : ℝ)

noncomputable def epsilon_six (K : ℕ) : ℝ := inverse_combined_bound K / 6

noncomputable def epsilon_seventy_eight (K : ℕ) : ℝ := inverse_combined_bound K / 78

def base_exponent_param : ℕ := 160 * derived_exponent + 2

def scaled_power_bound_valuation_height_bounds_5 (K : ℕ) : ℕ := 20 * 4 ^ (base_exponent_param - 1) * linear_in_K K

def combined_bound_valuation_height_bounds_5_3 (K : ℕ) : ℕ :=
  max ((58).factorial * (2 * 4 ^ base_exponent_param))
    (exponential_in_H (base_exponent_eight * scaled_power_bound_valuation_height_bounds_5 K))

def quadratic_bound_valuation_height_bounds_5 (K : ℕ) : ℕ :=
  2 * ((combined_bound_valuation_height_bounds_5_3 K + 1) * (combined_bound_valuation_height_bounds_5_3 K + 1) * (2 * 4 ^ combined_bound_valuation_height_bounds_5_3 K)) + 1

def final_bound_valuation_height_bounds_5_4 (K c : ℕ) : ℕ :=
  max (4 * (c + base_exponent_eight) * combined_bound_valuation_height_bounds_5_2 K + 1) (quadratic_bound_valuation_height_bounds_5 K ^ 2)

def prop_height_lower_bound_from_hall : Prop :=
  ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → canonical_height_lower_bound_valuation_height_bounds_5_2 (inverse_combined_bound K)

def prop_log_discriminant_height_from_hall : Prop :=
  ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → log_discriminant_height_bound_valuation_height_bounds_5 (epsilon_six K)

def prop_torsion_order_bounded_from_hall : Prop :=
  ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → torsion_order_bounded (combined_bound_valuation_height_bounds_5_3 K)

def prop_torsion_subgroup_bounded_from_hall : Prop :=
  ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → torsion_subgroup_bounded (quadratic_bound_valuation_height_bounds_5 K)

def final_bound_proposition : Prop :=
  ∀ K c : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → elliptic_curve_height_bound_valuation_height_bounds_5_6 c →
    mordell_finitely_generated_bound (final_bound_valuation_height_bounds_5_4 K c)

def canonical_height_transform_proposition : Prop :=
  ∀ K : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → canonical_height_lower_bound_property (epsilon_seventy_eight K)

def height_approximation_special_instance : Prop := height_approximation_bound_valuation_height_bounds_5 base_exponent_eight

def computability_bundle_proposition : Prop :=
  Computable combined_bound_valuation_height_bounds_5_2 ∧ Computable combined_bound_valuation_height_bounds_5_3 ∧ Computable quadratic_bound_valuation_height_bounds_5 ∧
    Computable₂ final_bound_valuation_height_bounds_5_4

end valuation_height_bounds_4
