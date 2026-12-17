import Proofs.theta_series_quadratic_forms

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Height Module

def height_inequality_property_matrix_quadratic_forms (g N c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : V (Fin g)) y x w, symmetric_positive_definite_imaginary Ω → residue_pair_def i y (evaluate_quadratic_form N Ω) → residue_pair_def i x (evaluation_2 N Ω a) →
    residue_pair_def i w (base_to_add_hom N Ω a) → (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def witt_vector_bound : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * def_factorial_power_bound g ≤ N → 4 ∣ N → height_inequality_property_matrix_quadratic_forms g N (c g N)

end matrix_quadratic_forms_2
