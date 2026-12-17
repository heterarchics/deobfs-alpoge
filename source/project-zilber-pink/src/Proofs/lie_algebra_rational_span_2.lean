import Proofs.triangular_lie_ideal
import Proofs.schinzel_bundle_existence
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def lie_algebra_rational_span_condition : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point (g + r) d e))
  (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (C : ℝ), good_set_conditions h S Γ → IsConnected S → (∀ p ∈ S, sym p.2.1 ∈ extended_siegel_domain g r) →
  (∀ γ ∈ Γ, fixes_low_vectors γ) → (∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖eval p.1 h‖ →
    ∀ i i', |(at_5 (sym p.2.1 : triplet_structure (g + r)) i i').im| ≤ C * R) →
  ∃ 𝔩 : Lie (g + r), (∀ p ∈ S, ∀ q ∈ S, to_onnf_abbrev (sym p.2.1 : triplet_structure (g + r)) - to_onnf_abbrev (sym q.2.1 : triplet_structure (g + r)) ∈ theta_series_lie_algebra.cons_bit 𝔩) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → multiplicative_submultiplicative (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, is_block_upper_triangular Y →
      A * Y - Y * A = ∑ i, c i • (omega_is_good (γ i).1 * Y * omega_is_good (γ i)⁻¹.1 - Y)
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
