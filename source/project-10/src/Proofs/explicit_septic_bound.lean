module
public import Proofs.composite_bound_functions
public import Proofs.weierstrass_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

def explicit_bound_formula_valuation_height_bounds_5_3 (c : ℕ) (P S : ℕ → ℕ) (n : ℕ) : ℕ :=
  80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1)

def bound_from_K_valuation_height_bounds_5 (K : ℕ → ℕ) : ℕ → ℕ := explicit_bound_formula_valuation_height_bounds_5_3 scaled_log_bound_valuation_height_bounds_5 composite_bound_function_valuation_height_bounds_5 (explicit_septic_bound_K K)

def conjecture_K_bound : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → l_function_denominator_bound_without_discriminant (bound_from_K_valuation_height_bounds_5 K)

def conjecture_explicit_bound : Prop :=
  ∀ (c : ℕ) (P S : ℕ → ℕ), lfunction_is_hasse → local_root_bounds_and_continuity → conductor_divides_level_valuation_height_bounds_5_3 → existence_small_period_lattice_point c →
    period_lfunction_inequality_valuation_height_bounds_5_3 → cusp_form_norm_bound_property P → lattice_min_bound_by_height_valuation_height_bounds_5_2 → weierstrass_max_coefficient_bound_valuation_height_bounds_5 S →
      l_function_denominator_bound_without_discriminant (explicit_bound_formula_valuation_height_bounds_5_3 c P S)

def computability_conditions : Prop :=
  Computable c_n_definition ∧ Computable composite_bound_function_valuation_height_bounds_5 ∧ Computable composite_cusp_bound ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (bound_from_K_valuation_height_bounds_5 K)

end valuation_height_bounds_4
