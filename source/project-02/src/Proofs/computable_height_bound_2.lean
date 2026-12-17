import Proofs.curve_height_bound_family

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties

open Module NumberField IsDedekindDomain smooth_proper_integral_curve

def computable_function_arithmetic : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
  height_bound_property_extended_scheme_height_properties g d ε (A (g, d, n))

def computable_number_field_bound_exists_extended_scheme_height_properties_3 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : smooth_proper_integral_curve F), 2 ≤ g → finrank ℚ F ≤ d → C.genus_2 = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, scale_selection C l ≠ 0 → fiber_multiplicity_lower_bound_exists C l m) → {l | scale_selection C l ≠ 0}.Finite ∧
    ∑ᶠ (l) (_ : scale_selection C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1) ∧
    ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), Irreducible G ∧ quadratic_extension_data (8 * g - 8) z G ∧
      sum_log_height_coefficients G ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
