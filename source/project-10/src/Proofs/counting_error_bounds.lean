module
public import Proofs.stable_mod_p_discriminant
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open diophantine_approximation_height_bounds valuation_height_bounds_4.abc_discriminant_gcd WeierstrassCurve

def counting_set_with_f_bound (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) : Set (ℤ × ℤ) :=
  {q | no_high_power_divisibility q.1 q.2 ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧ (product_of_powers_times_opaque f q.1 q.2 : ℝ) ≤ X}

def counting_error_bound_property (C : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, stable_mod_p_for_p_2_3 f → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X →
    (counting_set_with_f_bound f X).Finite ∧
    |((counting_set_with_f_bound f X).ncard : ℝ) - E_product f * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def main_counting_theorem_statement : Prop :=
  ∀ K C : ℕ → ℕ, approximation_property_K K → counting_bound_C C →
    counting_error_bound_property (global_bound_expression (amplified_bound_n K C) (bound_with_offset (amplified_bound_n K C)))

def multipliable_positive_constant_property : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, stable_mod_p_for_p_2_3 f →
    Multipliable (fun p : Nat.Primes => local_factor_weierstrass_curve_modular_arithmetic f p) ∧ 0 < E_product f

def counting_error_bound_with_exponent_sequence (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → (bounded_conductor_set X).Finite ∧
    |((bounded_conductor_set X).ncard : ℝ) - E_product_special * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def counting_error_bound_epsilon : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (bounded_conductor_set X).Finite ∧
    |((bounded_conductor_set X).ncard : ℝ) - E_product_special * X ^ ((5 : ℝ) / 6)| ≤
      C * X ^ ((5 : ℝ) / 6 - 1 / 3240 + ε)

def counting_function_asymptotic_equivalence : Prop :=
  0 < E_product_special ∧ (∀ X : ℝ, (bounded_conductor_set X).Finite) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun X : ℝ => ((bounded_conductor_set X).ncard : ℝ))
      fun X : ℝ => E_product_special * X ^ ((5 : ℝ) / 6)

def effective_error_bound_from_sequences : Prop :=
  ∀ K C : ℕ → ℕ, approximation_property_K K → counting_bound_C C →
    counting_error_bound_with_exponent_sequence (global_bound_expression (amplified_bound_n K C) (bound_with_offset (amplified_bound_n K C)))

def implies_epsilon_error_bound : Prop := abc_conjecture → counting_bound_arbitrary_exponent → counting_error_bound_epsilon

def implies_asymptotic_equivalence : Prop := abc_conjecture → counting_bound_arbitrary_exponent → counting_function_asymptotic_equivalence

def computability_of_constructed_sequence : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (global_bound_expression (amplified_bound_n K C) (bound_with_offset (amplified_bound_n K C)))

def existence_of_integral_model_and_kappa : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∃ (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type), isomorphic_over_q_p W E ∧ kodaira_type_classification W κ

def uniqueness_of_integral_model_and_kappa : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W W' : WeierstrassCurve ℤ_[p]) (κ κ' : kodaira_type), isomorphic_over_q_p W E → isomorphic_over_q_p W' E →
      kodaira_type_classification W κ → kodaira_type_classification W' κ' → κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation

def cusp_count_formula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type), isomorphic_over_q_p W E → kodaira_type_classification W κ →
      local_conductor_exponent_weierstrass_curve_modular_arithmetic E + κ.kodaira_type_to_nat = W.Δ.valuation + 1

def valuation_identity_for_diophantine_pair : Prop :=
  ∀ A B : ℤ, no_high_power_divisibility A B → elliptic_curve_discriminant A B ≠ 0 →
    global_conductor (weierstrass_curve_from_int A B) = product_of_powers_times_opaque local_conductor_of_pair A B

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
