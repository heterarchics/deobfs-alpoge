import Proofs.iterated_power_tower
import Proofs.bounded_homogeneous_matrix_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def height_decay_existence : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' η : ℝ, c'⁻¹ ≤ approximation_growth_bounds.E 4 R₀ ∧
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ dense_subfield_structure_def g c c' η

end matrix_quadratic_form_bounds
