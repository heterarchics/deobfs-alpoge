module
public import Proofs.subalgebra_valuation_bounds
public import Proofs.height_bound_finiteness
public import Proofs.bounded_algebraic_points_finiteness

@[expose] public section

namespace bounded_height_framework.V.main_estimates_and_descent

open diophantine_approximation_height_bounds NumberField Height Module

def bounded_height_elements_finite_count : Prop :=
  ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {z : F | logHeight₁ z ≤ B}.Finite ∧ {z : F | logHeight₁ z ≤ B}.ncard ≤ k

def main_conjecture_implication_height_bounds_valuations : Prop :=
  fg_subalgebra_nonvanishing_eval → valuation_product_inequality_height_bounds_valuations → valuation_extension_uniqueness_height_bounds_valuations → approximation_monotone_in_subalgebra → algebraic_independence_implies_algebraicity_height_bounds_valuations_3 → height_bound_via_aux_polynomial → entry_height_bound →
    bounded_height_elements_finite_count → pointwise_linear_growth_bound → bounded_algebraic_points_finiteness

end bounded_height_framework.V.main_estimates_and_descent
