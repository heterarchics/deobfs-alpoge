module
public import Proofs.frame_resultant_polynomial

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data
open Polynomial NumberField Height Module

open Classical in
def cyclotomic_resultant_bounds : Prop := ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin M → F), (monic_polynomial_from_coefficients_frame_multivariate_setup b).Separable →
    (∑ᶠ w : FinitePlace F, if degree_preservation_with_transcendental N (monic_polynomial_from_coefficients_frame_multivariate_setup b) w then 0 else Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      C * (∑ j, logHeight₁ (b j) + finrank ℚ F)

def root_height_bound_frame_multivariate_setup : Prop := ∀ M N : ℕ, 1 ≤ N → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F)
  (t y : F), y ^ N = (monic_polynomial_from_coefficients_frame_multivariate_setup b).eval t →
    logHeight₁ y ≤ M * logHeight₁ t + ∑ j, logHeight₁ (b j) + C * finrank ℚ F

end bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data
