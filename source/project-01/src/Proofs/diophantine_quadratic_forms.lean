import Proofs.height_quadratic_forms
import Proofs.empty_module_12

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K NumberField Height MvPolynomial Module

structure diophantine_approximation_data_matrix_quadratic_forms (g N : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L
  symm_implies : symmetric_positive_definite_imaginary Ω
  polarization_condition_dual_rational_subgroup : ∀ j, residue_pair_def i (y j) (evaluation_2 N Ω (j • a))
  dense : ∀ (Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (evaluation_2 N Ω (j • a)) Q = 0) →
    ∀ x, eval (evaluation_2 N Ω x) Q = 0

def diophantine_approximation_data_matrix_quadratic_forms.subquadratic_height_growth {g N : ℕ} {L : Type} [Field L] [NumberField L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (o.y j) ≤ (η + ε) * j ^ 2

def height_discriminant_bound_matrix_quadratic_forms (g N d c s : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L) (η : ℝ),
  finrank ℚ L ≤ d → o.subquadratic_height_growth η → logHeight (o.y 0) ≤ c * (η + 1 + s * Real.log |(discr L : ℝ)|)

def height_bound_with_discriminant_condition (g N d c : ℕ) (P : ℤ → Prop) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L)
  (η : ℝ), finrank ℚ L ≤ d → P (discr L) → o.subquadratic_height_growth η → 1 + logHeight (o.y 0) ≤ c * η

def conditional_height_bound_conjecture : Prop := ∀ g N d : ℕ, g ≠ 0 → 2 * def_factorial_power_bound g ≤ N → 4 ∣ N →
  (elimination_height_bounds.pls_height_bound_system → ∃ c, height_bound_with_discriminant_condition g N d c fun _ => True) ∧
    (elimination_height_bounds.height_bound_system → (∃ c, height_discriminant_bound_matrix_quadratic_forms g N d c 1) ∧ ∀ D : ℕ, ∃ c, height_bound_with_discriminant_condition g N d c (·.natAbs ≤ D))

end matrix_quadratic_forms_2
