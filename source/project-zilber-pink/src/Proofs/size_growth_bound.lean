module
public import Proofs.bounded_model_framework
public import Proofs.bounded_poly_mobius_data

@[expose] public section

namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_3

def size_growth_condition (size : ℕ → ℕ) : Prop :=
  ∀ (entropy_bound_function : ℕ → ℕ) (bounded_iff_threshold : ℕ → ℕ → ℕ), minimal_structure_bound_holds entropy_bound_function bounded_iff_threshold → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, entropy_bound_function (size b) ≤ G b) →
    auxiliary_height_bound_multivariable d G fun b m => 2 * scaled_bound_bounded_model_framework_2 size bounded_iff_threshold b m

theorem main_growth_bound_theorem_bounded_model_framework_2 {entropy_bound_function size G : ℕ → ℕ} {bounded_iff_threshold : ℕ → ℕ → ℕ} (hV : minimal_structure_bound_holds entropy_bound_function bounded_iff_threshold) (hF : size_growth_condition size)
    (hS : diophantine_approximation_dichotomy) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, entropy_bound_function (size b) ≤ G b)
    (hD : step_down_property G) (one_point_weighted_sum_probabilistic_independence_bounds : height_bound_property_algebraic_height_bounds_5_2 G) (hH : log_height_bound_property_algebraic_height_bounds_5 G) (hA : galois_descent_property_algebraic_height_bounds_5 G) (hP : finite_place_bounds)
    (hX : galois_invariance_of_value) (hM : monotonicity_property_algebraic_height_bounds_5) (d n : ℕ) :
    diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (degree_n_shifted_growth G (fun b m => 2 * scaled_bound_bounded_model_framework_2 size bounded_iff_threshold b m) d n) :=
  hS d G _ hG h₅ hD one_point_weighted_sum_probabilistic_independence_bounds hH hA (hF entropy_bound_function bounded_iff_threshold hV d G hk) hP hX hM n

end bounded_height_framework.height_bound_implications.bounded_model_framework
