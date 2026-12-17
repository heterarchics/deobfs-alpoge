import Proofs.normalized_log_discriminant

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField IsDedekindDomain Module

def properties_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F ∧
  (∀ B B' : ℕ, B ≤ B' → height_error_bound B F ≤ height_error_bound B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ height_error_bound B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ height_error_bound B F) ∧
  ∀ B c : ℕ, c * height_error_bound B F ≤ height_error_bound (c * B) F

end bounded_height_framework.algebraic_number_theory_minkowski
