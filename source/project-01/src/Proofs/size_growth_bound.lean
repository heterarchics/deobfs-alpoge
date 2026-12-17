module
public import Proofs.bounded_model_framework
public import Proofs.bounded_poly_mobius_data

@[expose] public section

namespace bounded_height_framework_2.height_bound_implications.bounded_model_framework
open bounded_height_framework_2.height_bound_implications.Core bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

def size_growth_condition (size : ℕ → ℕ) : Prop :=
  ∀ (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ), minimal_structure_bound_holds sum_lo_sq_times geometric_bound_sequence → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, sum_lo_sq_times (size b) ≤ G b) →
    auxiliary_height_bound_multivariable d G fun b m => 2 * scaled_bound_bounded_model_framework_2 size geometric_bound_sequence b m

theorem main_growth_bound_theorem_bounded_model_framework_2 {sum_lo_sq_times size G : ℕ → ℕ} {geometric_bound_sequence : ℕ → ℕ → ℕ} (hV : minimal_structure_bound_holds sum_lo_sq_times geometric_bound_sequence) (hF : size_growth_condition size)
    (hS : diophantine_approximation_dichotomy) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, sum_lo_sq_times (size b) ≤ G b)
    (hD : step_down_property G) (morphism_evaluation_at_points : height_bound_property_algebraic_height_bounds_5_2 G) (hH : log_height_bound_property_algebraic_height_bounds_5 G) (hA : galois_descent_property_algebraic_height_bounds_5 G) (hP : finite_place_bounds)
    (hX : galois_invariance_of_value) (hM : monotonicity_property_algebraic_height_bounds_5) (d n : ℕ) :
    diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (iterated_composite_one G (fun b m => 2 * scaled_bound_bounded_model_framework_2 size geometric_bound_sequence b m) d n) :=
  hS d G _ hG h₅ hD morphism_evaluation_at_points hH hA (hF sum_lo_sq_times geometric_bound_sequence hV d G hk) hP hX hM n

end bounded_height_framework_2.height_bound_implications.bounded_model_framework
