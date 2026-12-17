import Proofs.iterated_power_tower
import Proofs.quadratic_form_bounds_7
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def posdef_inverse_bound_matrix_quadratic_form_bounds_3 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ approximation_growth_bounds.E 1 R₀ ∧
  0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), p_adic_condition c Q χ → Q.PosDef ∧ p_adic_condition c' Q⁻¹ fun i => (χ i)⁻¹
def quadratic_form_entry_bound_matrix_quadratic_form_bounds_3 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ approximation_growth_bounds.E 2 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), p_adic_condition c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def transform_inverse_bound : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ approximation_growth_bounds.E 2 R₀ ∧
  0 < c' ∧ ∀ τ : triplet_structure g, hermite_reduction_conditions c τ →
  p_adic_condition c' (neg_j_times_tau τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(cast_to_complex τ + multiplicative_map_preserves_nilpotent (τ.map im)) i j| ≤ 1
def matrix_set_entry_bound : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ approximation_growth_bounds.E 5 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), p_adic_condition c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν

end matrix_quadratic_form_bounds
