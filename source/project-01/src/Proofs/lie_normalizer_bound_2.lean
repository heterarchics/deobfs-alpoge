import Proofs.iterated_power_tower
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def lie_normalizer_bound_property : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (𝔥 𝔫 : Lie g) τ N, compatible_tau_lie 𝔥 τ → compatible_tau_lie 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, is_dense_orbit_condition (𝔫 : Set (real_matrix g ℚ)) N'

end matrix_quadratic_form_bounds
