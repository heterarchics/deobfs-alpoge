module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

def growth_bound_condition_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : upper_range_set F K), basis_structure 𝓑 P₀ y g H →
    witt_vector_construction 𝓑 y H O → ∀ l (k : ℕ), ht (valuation_apply_x O (𝓑.D^[k] (𝓑.dual l)) / k.factorial) ≤ G (g + k) * (1 + H)

def lift_preserves_growth_bound_heights_valuations_kahler : Prop := ultrafilter_limit_field_axioms → ∀ G G' : ℕ → ℕ, Lift G G' → main_theorem_statement_heights_valuations_kahler G → growth_bound_condition_heights_valuations_kahler G'

def lift_preserves_strong_bound : Prop := ultrafilter_limit_field_axioms → ∀ G G' : ℕ → ℕ, Lift G G' → main_theorem_statement_heights_valuations_kahler G → growth_bound_condition_heights_valuations_kahler G →
  coefficient_height_bound_heights_valuations_kahler G'

end valuation_height_bounds_4.heights_valuations_kahler
