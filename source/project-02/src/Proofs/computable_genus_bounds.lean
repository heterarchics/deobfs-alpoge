import Proofs.curve_genus_conjecture

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module NumberField IsDedekindDomain smooth_proper_integral_curve

structure weak_weight_structure {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (g : ℕ) (ε A : ℝ) : Prop where
  nodal : frame_degree C 2 - frame_degree C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    (1 + ε) * ∑ᶠ l, threshold_power C l * Real.log (Ideal.absNorm l.asIdeal) + A
  perturbed_point : frame_degree C 2 - frame_degree C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : count_in_N C l ≠ 0), (minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A
  scaled_genus_bound_result : height_bound_for_number_field C ((4 * g + 2 + ε) * (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : count_in_N C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) + A)
  discriminant_prime_sum_genus_bound : height_bound_for_number_field C ((4 * g + 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : count_in_N C l ≠ 0), ((2 * g + 1) / (g - 1) * minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A)

def reduction_axioms : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : smooth_proper_integral_curve F), 2 ≤ g → finrank ℚ F ≤ d → C.genus_2 = g → weak_weight_structure C g (1 / (n + 1)) (A (g, d, n))

def computable_linear_bound_exists : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : smooth_proper_integral_curve F) (e : ℝ), 2 ≤ g → finrank ℚ F ≤ d → C.genus_2 = g → e = (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : count_in_N C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) / (n + 1) + A (g, d, n) →
      height_bound_for_number_field C ((2 * g + 1) / (g - 1) * (frame_degree C 2 - frame_degree C 1) + e) ∧
        4 * (g - 1) * frame_degree C 1 ≤ g * (frame_degree C 2 - frame_degree C 1) + e

def computable_prime_sum_bound_exists : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : smooth_proper_integral_curve F), 2 ≤ g → finrank ℚ F ≤ d → C.genus_2 = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, count_in_N C l ≠ 0 → smoothness_condition_at_level_m C (l.valuation F).valuationSubring m) →
    ∑ᶠ (l) (_ : count_in_N C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end bounded_height_framework.scheme_height_bounds
