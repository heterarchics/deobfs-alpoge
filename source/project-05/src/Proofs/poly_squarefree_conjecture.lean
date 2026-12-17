module
public import Proofs.power_values_separable_poly
public import Proofs.orbit_prime_divisors
public import Proofs.rational_distance_crossing
public import Proofs.nonsquare_conjectures

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open valuation_log_height_conjectures

theorem second_difference_two_implies_quadratic_recurrence {M : ℕ} (h : second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 M) : quadratic_recurrence_characterization := ⟨M, h⟩

theorem no_perfect_power_values_implies_nonrepresentability {M : ℕ → ℕ} (h : no_perfect_power_values_mod_M_algebraic_height_bounds_2 M) : monic_polynomial_evaluation_nonrepresentability :=
  fun r hr => ⟨M r, h r hr⟩

theorem monic_power_detection_implication {M : ℕ → ℕ} (h : perfect_rth_power_implies_shifted_rth_power_algebraic_height_bounds_2 M) : monic_power_detection :=
  fun r hr => ⟨M r, h r hr⟩

theorem no_squares_in_initial_segment_implication {M : ℕ → ℕ} (h : no_rational_square_values_mod_M_algebraic_height_bounds_2 M) : diophantine_square_bounded_propositions.no_squares_in_initial_segment :=
  fun r hr => ⟨M r, h r hr⟩

theorem polynomial_eval_nonsquare_conjecture_implication {M : ℕ → ℕ} (h : no_nonsquare_rational_square_values_mod_M M) :
    diophantine_square_bounded_propositions.polynomial_eval_nonsquare_conjecture :=
  fun r => ⟨M r, fun f hf hr => h r f hf hr⟩

theorem no_squares_cubic_arithmetic_progression_implication {M : ℕ} (h : no_square_values_on_arithmetic_progression M) :
    diophantine_square_bounded_propositions.no_squares_cubic_arithmetic_progression := ⟨M, h⟩

def opaque_conj_prop_def : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (uniform_bound_orbit_prime F B → main_convergence_property_valuation_height_bounds_5 F) ∧
      (uniform_bound_orbit_prime_coprime F B → height_growth_property_valuation_height_bounds_5 F)) ∧
    ∀ B, integer_orbit_new_prime_divisor B → prime_divisor_growth_integers

def opaque_seq_conj_prop_def : Prop :=
  ∀ B, (bounded_function_crossing_bound B → line_intersection_complement_bound) ∧ (sphere_covering_property B → sphere_intersection_complement_bound)

def opaque_seq_conj_prop_def_2 : Prop :=
  ∀ B, (grid_covering_or_cardinality_bound B → complement_of_line_or_sphere_bounded) ∧ (vanishing_polynomial_degree_bound B → nonzero_poly_vanishing_on_set)

theorem grid_covering_finite_exception_implication {B : ℕ → ℕ} (h : grid_covering_with_restricted_property B) :
    grid_covering_finite_exception B :=
  fun g S p hp => (h g S p hp).imp_left fun ⟨Γ, h₁, h₂, _⟩ => ⟨Γ, h₁, h₂⟩

def bounded_coefficient_triple_condition : Prop :=
  ∀ B, (grid_covering_finite_exception B → complement_of_line_or_sphere_bounded) ∧ (dense_complement_property B → set_not_dense) ∧
    (grid_line_covering_with_exception B → infinite_set_contains_line_or_sphere)

def coprime_and_elementary_condition_algebraic_height_bounds_2_2 : Prop :=
  (∀ B, (rational_distance_bounded_algebraic_dependence B → rational_pythagorean_points_conjecture) ∧ (real_distance_rational_property_four_points B → real_pythagorean_points_conjecture)) ∧
    ∀ b, unit_square_rational_distance_property b → unit_square_pythagorean_conjecture

end valuation_height_bounds_4.algebraic_height_bounds
