import Proofs.derivative_height_conjecture

noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

def bounded_degree_bound_property_mordell_heights_and_laurent_derivatives (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), smooth_subalgebra_with_pole_count g A →
  (∀ w ∉ S, height_bounds_product_formula g A w.1) → ∀ m : ℕ, 0 < m → height_bound_for_derivative_data m (cast_succ_2 A E) (m * finrank F E *
    (a * sum_log_abs_norm_places (S : Set (FinitePlace F)) + b * Real.log |(NumberField.discr F : ℝ)| + B))

theorem bounded_degree_bound_epsilon_equivalence (g r : ℕ) (ε B : ℝ) : derivative_height_conjecture_statement g r ε B ↔ bounded_degree_bound_property_mordell_heights_and_laurent_derivatives g r (1 + ε) (1 + ε) B := by
  simp only [derivative_height_conjecture_statement, bounded_degree_bound_property_mordell_heights_and_laurent_derivatives, mul_add (1 + ε)]

def binomial_factor : Prop := ∀ a < (1 : ℝ), ∀ b B, ¬ bounded_degree_bound_property_mordell_heights_and_laurent_derivatives 2 1 a b B

def neg_degree_bound_g2_r2_and_odd : Prop := ∀ b < (1 : ℝ), ∀ a B,
  ¬ bounded_degree_bound_property_mordell_heights_and_laurent_derivatives 2 2 a b B ∧ ∀ r, 2 ≤ r → ¬ bounded_degree_bound_property_mordell_heights_and_laurent_derivatives (2 * r - 1) r a b B

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
