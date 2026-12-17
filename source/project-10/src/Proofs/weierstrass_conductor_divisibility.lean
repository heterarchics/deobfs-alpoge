module
public import Proofs.conductor_height_bounds
public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

def implication_invariant_to_minimal_model : Prop := invariant_under_variable_change_prop → minimal_model_exists_valuation_height_bounds_5_2

def implication_special_form_to_tate_minimality : Prop := existence_of_special_form → Tate_algorithm_minimality

def weierstrass_curve_conductor_divisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type), kodaira_type_classification W κ →
    (∀ n, κ ≠ .kodaira_type_n n) → (p : ℤ_[p]) ∣ W.c₄ ∧ (p : ℤ_[p]) ^ (κ.kodaira_type_to_nat + 1) ∣ W.Δ

def implication_valuation_bound_to_conductor_divisibility : Prop := valuation_bound_conclusion_weierstrass_curve_modular_arithmetic → weierstrass_curve_conductor_divisibility

def no_higher_power_divides_discriminant (p : ℕ) [Fact p.Prime] (κ : kodaira_type) (e : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ_[p], kodaira_type_classification W κ → ¬ (p : ℤ_[p]) ^ e ∣ W.Δ

def b8_exact_power_divisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → type_n_condition W n →
    nondivisibility_condition_n W n → (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.b₈

def p3_base_cases_6_7_8 : Prop :=
  no_higher_power_divides_discriminant 3 .ctor_kodaira_type 6 ∧ no_higher_power_divides_discriminant 3 .kodaira_type_2 7 ∧ no_higher_power_divides_discriminant 3 .ctor_variant 8

def p3_base_cases_12_13_14 : Prop :=
  no_higher_power_divides_discriminant 3 .kodaira_type_ctor 12 ∧ no_higher_power_divides_discriminant 3 .kodaira_type_intro 13 ∧
    no_higher_power_divides_discriminant 3 .kodaira_type_variant 14

def p3_inductive_discriminant_bound : Prop := ∀ n : ℕ, no_higher_power_divides_discriminant 3 (.kodaira_type_n_2 n) (n + 10)

def implication_b8_to_p3_inductive : Prop := b8_exact_power_divisibility → p3_inductive_discriminant_bound

def p2_base_cases_9_11_15_valuation_height_bounds_5_2 : Prop :=
  no_higher_power_divides_discriminant 2 .ctor_kodaira_type 9 ∧ no_higher_power_divides_discriminant 2 .ctor_variant 11 ∧ no_higher_power_divides_discriminant 2 .kodaira_type_ctor 15

def p2_base_cases_10_16 : Prop := no_higher_power_divides_discriminant 2 .kodaira_type_2 10 ∧ no_higher_power_divides_discriminant 2 .kodaira_type_intro 16

def p2_base_cases_13_17 : Prop := no_higher_power_divides_discriminant 2 (.kodaira_type_n_2 0) 13 ∧ no_higher_power_divides_discriminant 2 .kodaira_type_variant 17

def p2_odd_inductive_discriminant_bound : Prop := ∀ n : ℕ, Odd n → no_higher_power_divides_discriminant 2 (.kodaira_type_n_2 n) (n + 13)

def implication_b8_to_p2_odd_inductive : Prop := b8_exact_power_divisibility → p2_odd_inductive_discriminant_bound

def even_n_no_higher_power_divides_discriminant : Prop :=
  ∀ n : ℕ, Even n → 1 ≤ n → no_higher_power_divides_discriminant 2 (.kodaira_type_n_2 n) (n + 13)

def b8_divisibility_implies_even_n_congruence : Prop := b8_exact_power_divisibility → even_n_no_higher_power_divides_discriminant

def reduction_count_bounds_valuation_height_bounds_5_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → minimal_discriminant W →
    ∀ f : ℕ, f = local_conductor_exponent_weierstrass_curve_modular_arithmetic ((W.baseChange ℚ).baseChange ℚ_[p]) →
      (¬ (p : ℤ) ∣ W.Δ → f = 0) ∧ ((p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄ → f = 1) ∧
        ((p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ → 2 ≤ f ∧ f ≤ 2 + padicValNat p 1728)

def cusp_formula_implies_reduction_bounds : Prop :=
  cusp_count_formula → Tate_algorithm_minimality → valuation_bound_for_non_special_kappa_valuation_height_bounds_5_2 → reduction_count_bounds_valuation_height_bounds_5_2

def reduction_bounds_imply_conductor_properties : Prop := reduction_count_bounds_valuation_height_bounds_5_2 → conductor_divisibility_valuation_height_bounds_5_2 ∧ conductor_divides_1728_disc_valuation_height_bounds_5_2

def concrete_curve_global_conductor_equals_11 : Prop := global_conductor (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11

def cusp_formula_implies_concrete_conductor_11 : Prop := cusp_count_formula → concrete_curve_global_conductor_equals_11

end valuation_height_bounds_4
