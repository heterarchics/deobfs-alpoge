import Proofs.theta_approximation_bounds
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure)

def exists_uniform_exponent_bound_height_bounds_and_theta_series_approximation : Prop := ∃ e : ℕ, ∀ g r M (c₀ : separating_model_data g M), 64 ∣ M → 0 < M → ∀ T ∈ extended_siegel_domain g r, ∀ (O : ValuationSubring ℂ)
  (B : O.ValueGroup), theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → O.valuation 2 = 1 → 1 ≤ B → (∀ c, F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c ∈ O) →
  (∃ U, is_valid_cover U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c)) → ∀ (L n : ℕ) (a : lie_algebra_basis_structure (g + r)), 0 < L →
  ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n → O.valuation (units_map_matrix L c₀ T a) ≤ B ^ (e * (n ^ 2 + 1))
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
