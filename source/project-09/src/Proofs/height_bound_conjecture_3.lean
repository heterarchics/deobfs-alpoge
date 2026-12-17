module
public import Proofs.cross_ratio_height_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def height_bound_conjecture_height_conjectures_and_cross_ratio_3 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), weighted_homogeneous_height_conjectures_and_cross_ratio G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwise_independent x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_cross_product_inverse x) ≤ valuation_sum_height_conjectures_and_cross_ratio x + ε * injection_height_sum x + log |(discr F : ℝ)| + C

def height_bound_under_hypothesis : Prop := diophantine_approximation_height_bounds.affine_slope_growth_bound_diophantine_approximation_height_bounds → height_bound_conjecture_height_conjectures_and_cross_ratio_3

end bounded_height_framework.height_conjectures_and_cross_ratio
