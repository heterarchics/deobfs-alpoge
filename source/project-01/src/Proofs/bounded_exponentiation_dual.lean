import Proofs.iterated_power_tower
import Proofs.analytic_closure_props
set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex

def bounded_exponentiation_property : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (d : ℕ) (η s : ℝ), 0 ≤ η → 0 < s → ∃ M : ℕ, 0 < M ∧
  2 * 2 ^ n * d * (Real.log (2 * M ^ n + 1) + η) + Real.log 3 < M ^ 2 / (90 * s) ∧
  (2 * M ^ n : ℝ) ≤ (d + η + s + 2) ^ c
def dual_lattice_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), relation_data_fast_growing_bounds_algebraic E J θ → bounded_integral_family_bilinear_form_shift_operator k θ η →
  0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → (∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) → ω ∈ L → ω ≠ 0 →
  stabilizer_of_intermediate_field E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → IsLeast (dual_vector_structure J (evaluate_over_D ω)) W →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + squared_norm_vector E J (evaluate_over_D ω) + 2) ^ c ∧
    ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * sigma_ratio E w w' = z

end bilinear_form_shift_operator
