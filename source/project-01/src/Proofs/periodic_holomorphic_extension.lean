import Mathlib
import Proofs.gamma_transform_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.trilinear_bound_growth_estimates

open Metric

def periodic_holomorphic_extension_to_ball : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f upper_half_plane_abc_analytic_foundation → (∀ u ∈ upper_half_plane_abc_analytic_foundation, f (u + 1) = f u) →
    (∀ u ∈ upper_half_plane_abc_analytic_foundation, |u.re| ≤ 1 → ‖f u‖ ≤ K) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ u ∈ upper_half_plane_abc_analytic_foundation, g (e_anticommutation u) = f u

end abc_analytic_foundation.I.trilinear_bound_growth_estimates
