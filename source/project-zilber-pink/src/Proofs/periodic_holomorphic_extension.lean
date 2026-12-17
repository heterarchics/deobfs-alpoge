import Mathlib
import Proofs.gamma_transform_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.trilinear_bound_growth_estimates

open Metric

def periodic_holomorphic_extension_to_ball : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f bounded_coefficient_condition_bounded_growth_radical → (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f (u + 1) = f u) →
    (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, |u.re| ≤ 1 → ‖f u‖ ≤ K) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, g (exp_decay_factor u) = f u

end abc_analytic_foundation.I.trilinear_bound_growth_estimates
