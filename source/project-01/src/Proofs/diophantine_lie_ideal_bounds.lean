import Proofs.bounded_homogeneous_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def diophantine_approximation_property_matrix_quadratic_form_bounds_3 : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∃ c C : ℝ, 0 < c ∧ ∀ τ ∈ symm_implies g, ∀ T ∈ 𝒯, ∀ Y : ℝ, 0 ≤ Y →
  Real.exp (-Y) * ‖rational_theta_series M τ‖ ^ 4 ^ g ≤ ‖chi_extended M T τ‖ → ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (H_det_one γ.1 τ) ∧
    sum_of_diagonal_imaginary_parts (H_det_one γ.1 τ) ≤ C * (1 + Y) ∧ ∀ i j, |cast_to_complex (H_det_one γ.1 τ) i j| ≤ C * (1 + Y)
def positivity_preservation_property : Prop := ∀ g (τ : ℂ → valuation_ring_structure g), structure_differentiable_at_zero (zero_adjoined_range τ) → (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ symm_implies g) →
  ∀ t : ℂ, ‖t‖ ≤ 1 / 2 → ((3 : ℝ) • neg_j_times_tau (τ 0) - neg_j_times_tau (τ t)).PosSemidef ∧ ((3 : ℝ) • neg_j_times_tau (τ t) - neg_j_times_tau (τ 0)).PosSemidef
def lie_ideal_nerette_bound : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔥 𝔫 : Lie g) τ N, compatible_tau_lie 𝔥 τ → compatible_tau_lie 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, is_dense_orbit_condition (𝔫 : Set (real_matrix g ℚ)) N'

end matrix_quadratic_form_bounds
