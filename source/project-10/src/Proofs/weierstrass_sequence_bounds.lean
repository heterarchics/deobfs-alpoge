module
public import Proofs.weierstrass_height_bounds
public import Proofs.diophantine_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

def cubic_diophantine_sequence_bound : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → cubic_diophantine_bound (cubic_bound_K K)

def max_triple_sequence_bound : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → max_triple_bound (septic_bound_K K)

def weierstrass_max_coefficient_sequence_bound : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → weierstrass_max_coefficient_bound_valuation_height_bounds_5 (explicit_septic_bound_K K)

def weierstrass_discriminant_sequence_bound : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → weierstrass_discriminant_bound_valuation_height_bounds_5 (explicit_septic_bound_K K)

def weierstrass_coefficient_bounding_sequence_property : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) →
    weierstrass_coefficient_bounding_function_valuation_height_bounds_5 (scaled_septic_bound_K K)

def weierstrass_log_height_sequence_bound : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → weierstrass_log_height_bound_valuation_height_bounds_5 (linear_bound_K K)

def weierstrass_period_lower_sequence_bound : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → weierstrass_period_lower_bound_valuation_height_bounds_5 (quadratic_bound_K K)

def weierstrass_prime_factor_count_sequence_bound : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) →
    weierstrass_prime_factor_count_bound_valuation_height_bounds_5 (exponential_bound_K K)

def computability_of_seven_transforms : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (cubic_bound_K K) ∧ Computable (septic_bound_K K) ∧ Computable (explicit_septic_bound_K K) ∧
      Computable (scaled_septic_bound_K K) ∧ Computable (linear_bound_K K) ∧
      Computable (quadratic_bound_K K) ∧ Computable (exponential_bound_K K)

def double_sequence_result_a : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, extended_graph_type d (1 / ((t : ℝ) + 1)) (A d t)) →
    faltings_height_bound_A (helper_A_seven_times_plus_twelve A) ∧ conductor_height_bound_A (helper_A_seven_times_plus_twelve A)

def double_sequence_result_b : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, height_bound_property_diophantine_approximation_height_bounds d (1 / ((t : ℝ) + 1)) (C d t)) →
    faltings_height_bound_C (helper_C_seven_times_plus_seventy_two C) ∧ conductor_height_bound_C (helper_C_seven_times_plus_seventy_two C)

def double_sequence_result_c : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, extended_graph_type d (1 / ((t : ℝ) + 1)) (A d t)) →
    minimal_discriminant_height_bound_A (helper_A_seven_times_plus_twelve A) ∧ szpiro_height_bound_with_log_discriminant_coefficient (helper_A_two_times_plus_twelve A)

def bounded_function_yields_two_properties_valuation_height_bounds_5_3 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, height_bound_property_diophantine_approximation_height_bounds d (1 / ((t : ℝ) + 1)) (C d t)) →
    minimal_discriminant_height_bound_C (helper_C_seven_times_plus_seventy_two C) ∧
      szpiro_height_bound_with_normalized_discriminant_term (helper_C_two_times_plus_fifteen C)

def bounded_function_yields_single_property_valuation_height_bounds_5_3 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, extended_graph_type d (1 / ((t : ℝ) + 1)) (A d t)) →
    conductor_height_finite_set_bound (helper_A_base_case A)

def computable_binary_function_preserves_computability_valuation_height_bounds_5_2 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, Computable₂ A →
    Computable₂ (helper_A_seven_times_plus_twelve A) ∧ Computable₂ (helper_C_seven_times_plus_seventy_two A) ∧
      Computable₂ (helper_A_two_times_plus_twelve A) ∧ Computable₂ (helper_C_two_times_plus_fifteen A) ∧
      Computable (helper_A_base_case A)

def two_hypotheses_imply_conclusion_a : Prop := abc_inequality_implies_abc_variant → abc_implies_hall → cubic_diophantine_sequence_bound

def two_hypotheses_imply_conclusion_b : Prop := abc_inequality_implies_abc_variant → abc_implies_hall_with_radical → max_triple_sequence_bound

def four_hypotheses_imply_conclusion : Prop :=
  abc_inequality_implies_abc_variant → abc_implies_hall_with_radical → bounded_sixth_power_divisor → hall_implies_curve_bound_valuation_height_bounds_5_2 → weierstrass_max_coefficient_sequence_bound

def single_hypothesis_yields_conjunction : Prop := weierstrass_max_coefficient_sequence_bound → weierstrass_discriminant_sequence_bound ∧ weierstrass_coefficient_bounding_sequence_property

def single_hypothesis_implies_conclusion_prop : Prop := szpiro_explicit_bound_for_integral_curves → weierstrass_log_height_sequence_bound

def epsilon_K_bound_implies_conclusion_prop : Prop :=
  height_lower_bound_c4_c6 → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 →
    (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K → curve_coefficient_bound_via_hall ε K) → weierstrass_period_lower_sequence_bound

def divisor_count_polynomial_bound_valuation_height_bounds_5_4 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → (n.divisors.card : ℝ) ≤ ((2 * k) ^ 2 ^ k : ℕ) * (n : ℝ) ^ (1 / (k : ℝ))

def divisor_bound_implies_single_sequence_result : Prop :=
  divisor_count_polynomial_bound_valuation_height_bounds_5_4 → weierstrass_max_coefficient_sequence_bound → weierstrass_prime_factor_count_sequence_bound

def four_hypotheses_imply_epsilon_bound_prop : Prop :=
  epsilon_bound_derivation → local_bound_inequality → global_height_bounds → degenerate_curve_height_bound → double_sequence_result_a

def four_hypotheses_imply_constant_bound_prop : Prop :=
  constant_bound_derivation → local_bound_inequality → global_height_bounds → degenerate_curve_height_bound → double_sequence_result_b

def two_hypotheses_imply_conclusion_e_prop : Prop := conjecture_height_inequality_epsilon → height_bound_log_1729_valuation_height_bounds_5_3 → double_sequence_result_c

def two_hypotheses_imply_bounded_function_prop : Prop :=
  conjecture_height_inequality_epsilon → height_bound_log_1729_valuation_height_bounds_5_3 → bounded_function_yields_two_properties_valuation_height_bounds_5_3

def computable_binary_implies_property_via_construction : Prop :=
  ∀ A : ℕ → ℕ → ℕ, conductor_height_bound_A (helper_A_seven_times_plus_twelve A) → conductor_height_finite_set_bound (helper_A_base_case A)

def conjunction_of_five_sequence_implications : Prop :=
  (∀ C : ℕ → ℕ, weierstrass_max_coefficient_bound_valuation_height_bounds_5 C → curve_height_bound_by_radical) ∧ (∀ C : ℕ → ℕ, weierstrass_discriminant_bound_valuation_height_bounds_5 C → discriminant_bound_by_radical) ∧
    (∀ C : ℕ → ℕ, weierstrass_log_height_bound_valuation_height_bounds_5 C → szpiro_conjecture_valuation_height_bounds_5) ∧
    (∀ A : ℕ → ℕ → ℕ, faltings_height_bound_A A → height_bound_with_delta) ∧
    (∀ A : ℕ → ℕ → ℕ, szpiro_height_bound_with_log_discriminant_coefficient A → opaque_height_upper_bound_half_coefficient)

end valuation_height_bounds_4
