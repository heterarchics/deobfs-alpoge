module
public import Proofs.counting_error_bounds

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd WeierstrassCurve

def weierstrass_variable_change_equivalence {p : ℕ} [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) : Prop :=
  ∃ r s t : ℤ_[p], W' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W

def quadratic_congruence_root_exists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]), ¬ (p : ℤ_[p]) ∣ a → (p : ℤ_[p]) ∣ b ^ 2 - 4 * a * c →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 2 * a * x + b ∧ (p : ℤ_[p]) ∣ a * x ^ 2 + b * x + c

def cubic_congruence_root_exists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]),
    (p : ℤ_[p]) ∣ a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 3 * x ^ 2 + 2 * a * x + b ∧
      (p : ℤ_[p]) ∣ x ^ 3 + a * x ^ 2 + b * x + c

def singular_curve_reduction_step1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), (p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ →
    ∃ W' : WeierstrassCurve ℤ_[p], weierstrass_variable_change_equivalence W W' ∧ p_divides_a3_a4_a6_b2 W'

def singular_curve_reduction_step2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), p_divides_a3_a4_a6_b2 W →
    (p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
    ∃ W' : WeierstrassCurve ℤ_[p], weierstrass_variable_change_equivalence W W' ∧ divisibility_conditions W' 1 1 2 2 3

def singular_curve_reduction_step3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (divisibility_conditions W 1 1 2 2 3 → (p : ℤ_[p]) ^ 7 ∣ weierstrass_discriminant_expr W →
      ∃ W' : WeierstrassCurve ℤ_[p], weierstrass_variable_change_equivalence W W' ∧ divisibility_conditions W' 1 1 2 3 4) ∧
    (divisibility_conditions W 1 2 2 3 4 → (p : ℤ_[p]) ^ 5 ∣ W.b₆ →
      ∃ W' : WeierstrassCurve ℤ_[p], weierstrass_variable_change_equivalence W W' ∧ divisibility_conditions W' 1 2 3 3 5)

def singular_curve_full_reduction : Prop := quadratic_congruence_root_exists → cubic_congruence_root_exists → singular_curve_reduction_step3

def valuation_induction_step : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → type_n_condition W n →
    ¬ nondivisibility_condition_n W n →
    ∃ W' : WeierstrassCurve ℤ_[p], weierstrass_variable_change_equivalence W W' ∧ type_n_condition W' (n + 1)

def valuation_induction_implication_weierstrass_curve_modular_arithmetic_3 : Prop := quadratic_congruence_root_exists → valuation_induction_step

def valuation_bound_conclusion_weierstrass_curve_modular_arithmetic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → type_n_condition W n →
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ W.c₄ ∧ (p ≠ 2 → ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄)

def existence_of_special_form : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ_[p], weierstrass_variable_change_equivalence W W' ∧
      ((∃ κ, kodaira_type_classification W' κ) ∨ divisibility_conditions W' 1 2 3 4 6)

def main_implication_chain_1_weierstrass_curve_modular_arithmetic : Prop := singular_curve_reduction_step1 → singular_curve_reduction_step2 → singular_curve_reduction_step3 → valuation_induction_step → valuation_bound_conclusion_weierstrass_curve_modular_arithmetic → existence_of_special_form

def special_form_implies_conductor : Prop := existence_of_special_form → existence_of_integral_model_and_kappa

def divisibility_transfer_a6_b8_b6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), weierstrass_variable_change_equivalence W W' →
    p_divides_a3_a4_a6_b2 W → p_divides_a3_a4_a6_b2 W' →
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 2 ∣ W'.a₆) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W'.b₈) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
      (p : ℤ_[p]) ^ 3 ∣ W'.b₆)

def divisibility_transfer_type_II_weierstrass_curve_modular_arithmetic_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), weierstrass_variable_change_equivalence W W' →
    (divisibility_conditions W 1 1 2 2 3 → divisibility_conditions W' 1 1 2 2 3 →
      (p : ℤ_[p]) ^ 7 ∣ weierstrass_discriminant_expr W → (p : ℤ_[p]) ^ 7 ∣ weierstrass_discriminant_expr W') ∧
    (divisibility_conditions W 1 1 2 3 4 → divisibility_conditions W' 1 1 2 3 4 →
      (p : ℤ_[p]) ^ 2 ∣ W.a₂ → (p : ℤ_[p]) ^ 2 ∣ W'.a₂)

def divisibility_transfer_type_III : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), weierstrass_variable_change_equivalence W W' →
    (divisibility_conditions W 1 2 2 3 4 → divisibility_conditions W' 1 2 2 3 4 →
      (p : ℤ_[p]) ^ 5 ∣ W.b₆ → (p : ℤ_[p]) ^ 5 ∣ W'.b₆) ∧
    (divisibility_conditions W 1 2 3 3 5 → divisibility_conditions W' 1 2 3 3 5 →
      (p : ℤ_[p]) ^ 4 ∣ W.a₄ → (p : ℤ_[p]) ^ 4 ∣ W'.a₄) ∧
    (divisibility_conditions W 1 2 3 4 5 → divisibility_conditions W' 1 2 3 4 5 →
      (p : ℤ_[p]) ^ 6 ∣ W.a₆ → (p : ℤ_[p]) ^ 6 ∣ W'.a₆)

def invariant_transfer_isomorphic_weierstrass_curve_modular_arithmetic_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (n : ℕ), weierstrass_variable_change_equivalence W W' → 1 ≤ n →
    type_n_condition W n → type_n_condition W' n → nondivisibility_condition_n W n → nondivisibility_condition_n W' n

def unique_tate_parameter : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : kodaira_type),
    weierstrass_variable_change_equivalence W W' → kodaira_type_classification W κ →
    (∀ κ' : kodaira_type, kodaira_type_classification W' κ' → κ = κ') ∧ ¬ divisibility_conditions W' 1 2 3 4 6

def main_implication_chain_2_weierstrass_curve_modular_arithmetic : Prop :=
  divisibility_transfer_a6_b8_b6 → divisibility_transfer_type_II_weierstrass_curve_modular_arithmetic_3 → divisibility_transfer_type_III → invariant_transfer_isomorphic_weierstrass_curve_modular_arithmetic_3 → unique_tate_parameter

def tate_param_implies_conductor_2 : Prop := unique_tate_parameter → uniqueness_of_integral_model_and_kappa

def tate_param_valuation_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type), W.Δ ≠ 0 →
    kodaira_type_classification W κ → κ.kodaira_type_to_nat ≤ W.Δ.valuation + 1

def valuation_bound_implication_weierstrass_curve_modular_arithmetic : Prop := valuation_bound_conclusion_weierstrass_curve_modular_arithmetic → tate_param_valuation_bound

def conductor_and_bound_implies_result : Prop := uniqueness_of_integral_model_and_kappa → tate_param_valuation_bound → cusp_count_formula

def tate_param_preservation_approx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : kodaira_type) (T : ℕ), 7 ≤ T →
    (∀ n, κ = .kodaira_type_n_2 n → n + 5 ≤ T) → W'.a₁ = W.a₁ → W'.a₂ = W.a₂ → W'.a₃ = W.a₃ →
    (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ → (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ → W'.Δ ≠ 0 →
    W'.Δ.valuation = W.Δ.valuation → W.Δ ≠ 0 → kodaira_type_classification W κ → kodaira_type_classification W' κ

def approximate_model_existence_weierstrass_curve_modular_arithmetic_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : ℤ) (W : WeierstrassCurve ℤ_[p]), elliptic_curve_discriminant A B ≠ 0 →
    isomorphic_over_q_p W ((weierstrass_curve_from_int A B).baseChange ℚ_[p]) →
    W.Δ ≠ 0 ∧
    (padicValInt p (16 * elliptic_curve_discriminant A B) < W.Δ.valuation → 48 * (p : ℤ_[p]) ^ 4 ∣ W.c₄) ∧
    ∀ (A' B' : ℤ) (M T : ℕ), A ≡ A' [ZMOD (p : ℤ) ^ M] → B ≡ B' [ZMOD (p : ℤ) ^ M] →
      2 * T + padicValInt p (16 * elliptic_curve_discriminant A B) ≤ 2 * M + W.Δ.valuation →
      3 * T + 6 + padicValInt p (16 * elliptic_curve_discriminant A B) ≤ 3 * M + W.Δ.valuation →
      ∃ W' : WeierstrassCurve ℤ_[p], isomorphic_over_q_p W' ((weierstrass_curve_from_int A' B').baseChange ℚ_[p]) ∧
        W'.a₁ = W.a₁ ∧ W'.a₂ = W.a₂ ∧ W'.a₃ = W.a₃ ∧ (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ ∧
        (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ ∧
        W'.Δ * (elliptic_curve_discriminant A B : ℤ_[p]) = W.Δ * (elliptic_curve_discriminant A' B' : ℤ_[p])

def main_implication_chain_3_weierstrass_curve_modular_arithmetic : Prop :=
  approximate_model_existence_weierstrass_curve_modular_arithmetic_3 → tate_param_preservation_approx → valuation_bound_conclusion_weierstrass_curve_modular_arithmetic → stable_mod_p_for_p_2_3 local_conductor_of_pair

def valuation_cases_for_kappa : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type),
    W.Δ ≠ 0 → kodaira_type_classification W κ → ¬ ((p : ℤ_[p]) ^ 4 ∣ W.c₄ ∧ (p : ℤ_[p]) ^ 12 ∣ W.Δ) ∧
    (¬ (p : ℤ_[p]) ∣ W.Δ → κ.kodaira_type_to_nat = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → ¬ (p : ℤ_[p]) ∣ W.c₄ → 1 + κ.kodaira_type_to_nat = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ → 2 + κ.kodaira_type_to_nat = W.Δ.valuation + 1)

def valuation_eq_kappa_plus_one : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type),
    (∀ n, κ ≠ .kodaira_type_n n) → (∀ n, κ ≠ .kodaira_type_n_2 (n + 1)) → W.Δ ≠ 0 → kodaira_type_classification W κ →
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = κ.kodaira_type_to_nat + 1

def valuation_eq_n_plus_six : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → W.Δ ≠ 0 →
    type_n_condition W n → nondivisibility_condition_n W n → (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = n + 6

def main_valuation_implication : Prop := valuation_eq_kappa_plus_one → valuation_eq_n_plus_six → valuation_bound_conclusion_weierstrass_curve_modular_arithmetic → valuation_cases_for_kappa

def conductor_equals_discriminant_proposition : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ, not_highly_divisible p A B → elliptic_curve_discriminant A B ≠ 0 →
    local_conductor_of_pair p A B = correction_exponent_weierstrass_curve_modular_arithmetic p A B

def conductor_implication_chain_proposition : Prop := existence_of_integral_model_and_kappa → valuation_cases_for_kappa → conductor_equals_discriminant_proposition

def conductor_implies_main_result_proposition : Prop := conductor_equals_discriminant_proposition → valuation_identity_for_diophantine_pair

def invariant_under_variable_change_prop : Prop :=
  ∀ (C : VariableChange ℚ) (E : WeierstrassCurve ℚ), global_conductor (C • E) = global_conductor E

def surjectivity_of_integer_pair_map : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ A B : ℤ, no_high_power_divisibility A B ∧ elliptic_curve_discriminant A B ≠ 0 ∧
    iso_class_mk (weierstrass_curve_from_int A B) = iso_class_mk E

def injectivity_of_integer_pair_map_weierstrass_curve_modular_arithmetic_3 : Prop :=
  ∀ A B A' B' : ℤ, no_high_power_divisibility A B → no_high_power_divisibility A' B' →
    iso_class_mk (weierstrass_curve_from_int A B) = iso_class_mk (weierstrass_curve_from_int A' B') → A = A' ∧ B = B'

def bijection_integer_pairs_to_bounded_conductor_curves : Prop :=
  ∀ X : ℝ, Set.BijOn (fun q : ℤ × ℤ => iso_class_mk (weierstrass_curve_from_int q.1 q.2))
    (counting_set_with_f_bound local_conductor_of_pair X) (bounded_conductor_set X)

def main_bijection_implication : Prop :=
  surjectivity_of_integer_pair_map → injectivity_of_integer_pair_map_weierstrass_curve_modular_arithmetic_3 → invariant_under_variable_change_prop → valuation_identity_for_diophantine_pair →
    bijection_integer_pairs_to_bounded_conductor_curves

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
