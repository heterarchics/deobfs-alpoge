module
public import Proofs.elliptic_curve_height_bounds_3

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain Real Module diophantine_approximation_height_bounds Height

def finite_place_log_formula_height_valuation_decomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    Real.posLog (FinitePlace.mk v x) = max 0 (-(neg_log_valuation v x : ℝ)) * local_height_weight v

def negative_part_log_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(neg_log_valuation v x : ℝ)) * local_height_weight v) ≤ logHeight₁ x

def valuation_of_inverse_height_valuation_decomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F),
    neg_log_valuation v x⁻¹ = -neg_log_valuation v x

def positive_part_log_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (neg_log_valuation v x : ℝ) * local_height_weight v) ≤ logHeight₁ x

def log_height_of_rational_integer : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    logHeight₁ (n : F) = finrank ℚ F * log n

def log_height_shift_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    logHeight₁ (x - 1) ≤ logHeight₁ x + finrank ℚ F * log 2

def finite_nonzero_valuations : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    {v : HeightOneSpectrum (𝓞 F) | neg_log_valuation v x ≠ 0}.Finite

def height_decomposition_inequality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      normalized_varying_places_height x ≤ naive_height_function a b c x +
        (a * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (neg_log_valuation v x : ℝ) * local_height_weight v) +
          b * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (neg_log_valuation v (x - 1) : ℝ) * local_height_weight v) +
          c * (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(neg_log_valuation v x : ℝ)) * local_height_weight v)) / finrank ℚ F

def main_theorem_hypotheses_a_height_valuation_decomposition : Prop :=
  negative_part_log_height_bound → positive_part_log_height_bound → log_height_shift_bound → height_decomposition_inequality → uniform_height_bound_exists_diophantine_approximation_height_bounds → height_bound_with_discriminant_term

def main_theorem_hypotheses_b_height_valuation_decomposition : Prop :=
  negative_part_log_height_bound → positive_part_log_height_bound → log_height_shift_bound → height_decomposition_inequality → uniform_bounded_degree → height_bound_with_multiplicative_constant

end bounded_height_framework.height_valuation_decomposition
