module
public import Proofs.kodaira_type_classify
public import Proofs.l_function_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds valuation_height_bounds_4.weierstrass_curve_modular_arithmetic Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

def minimal_model_exists_valuation_height_bounds_5_2 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
    W.baseChange ℚ = C • E ∧ minimal_discriminant W ∧ global_conductor (W.baseChange ℚ) = global_conductor E

def conductor_divisibility_valuation_height_bounds_5_2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    1 ≤ global_conductor (W.baseChange ℚ) ∧ curve_radical_bound W ∣ global_conductor (W.baseChange ℚ)

def conductor_divides_1728_disc_valuation_height_bounds_5_2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    global_conductor (W.baseChange ℚ) ∣ 1728 * curve_radical_bound W

def non_nonsingular_reduction_points {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}

noncomputable def conductor_exponent_at_p {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℕ :=
  (AddSubgroup.closure (non_nonsingular_reduction_points W)).index

noncomputable def conductor_product (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    conductor_exponent_at_p (W.baseChange ℤ_[p])

def conductor_bounds : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    (∀ (p : ℕ) [Fact p.Prime], 1 ≤ conductor_exponent_at_p (W.baseChange ℤ_[p]) ∧
      conductor_exponent_at_p (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ)) ∧
    conductor_product W ≤ W.Δ.natAbs.divisors.card

def height_bound_conjecture_valuation_height_bounds_5_4 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    minimal_discriminant W → ∀ N : ℕ, N = global_conductor (W.baseChange ℚ) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ height_bound_expression_valuation_height_bounds_5 ε K N ^ 12 ∧
      integral_height_integer_curve W ≤ log (height_bound_expression_valuation_height_bounds_5 ε K N) ∧
      ∀ k : ℕ, 1 ≤ k → (conductor_product W : ℝ) ≤ (2 * k) ^ 2 ^ k * height_bound_expression_valuation_height_bounds_5 ε K N ^ (12 / k : ℝ)

def l_function_value_bound_valuation_height_bounds_5 : Prop :=
  integral_modular_form_existence → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W → ∀ N : ℕ, N = global_conductor (W.baseChange ℚ) →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), elliptic_cusp_form_setup W L f ∧
        M ∣ 1728 * N ∧ N ∣ 1728 * M ∧ 1 ≤ c ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_orbit_count (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * height_bound_expression_valuation_height_bounds_5 ε K N ^ 2

def Tate_algorithm_minimality : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → minimal_discriminant W →
    ∃ (C : VariableChange ℤ_[p]) (κ : kodaira_type), C.u = 1 ∧ kodaira_type_classification (C • W.baseChange ℤ_[p]) κ

def valuation_bound_for_non_special_kappa_valuation_height_bounds_5_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type), W.Δ ≠ 0 → kodaira_type_classification W κ →
    (∀ n, κ ≠ .kodaira_type_n n) → (p : ℤ_[p]) ∣ W.c₄ ∧ κ.kodaira_type_to_nat + 1 ≤ W.Δ.valuation ∧
      W.Δ.valuation ≤ κ.kodaira_type_to_nat + 1 + padicValNat p 1728

def tate_curve_group_is_closed_valuation_height_bounds_5_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    (AddSubgroup.closure (non_nonsingular_reduction_points W) : Set _) = non_nonsingular_reduction_points W

def invariant_under_variable_change_valuation_height_bounds_5_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]),
    conductor_exponent_at_p (C • W) = conductor_exponent_at_p W

def points_in_tate_subgroup_via_norm_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₁ y₁ x₂ y₂ : ℚ_[p]) (h₁ h₂) (r : ℝ),
    divisibility_conditions W 1 1 1 1 1 → ‖x₁‖ < 1 → ‖x₂‖ < 1 → 0 < r →
    (‖x₁ - x₂‖ ≤ r ∧ r ≤ ‖y₁ - y₂‖ ∨ ‖y₁ + y₂ + W.a₁ * x₁ + W.a₃‖ ≤ r ∧
      r ≤ ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂‖) →
      (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.baseChange ℚ_[p]).toAffine.Point) ∈ non_nonsingular_reduction_points W

def bounded_by_kappa : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type), W.Δ ≠ 0 → kodaira_type_classification W κ →
    (∀ n, κ ≠ .kodaira_type_n n) → 1 ≤ conductor_exponent_at_p W ∧ conductor_exponent_at_p W ≤ min 4 κ.kodaira_type_to_nat

def main_implication_non_special : Prop := invariant_under_variable_change_valuation_height_bounds_5_3 → points_in_tate_subgroup_via_norm_condition → bounded_by_kappa

def bounded_by_special_index : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), kodaira_type_classification W (.kodaira_type_n n) →
    1 ≤ conductor_exponent_at_p W ∧ conductor_exponent_at_p W ≤ max n 1

def main_implication_special : Prop := invariant_under_variable_change_valuation_height_bounds_5_3 → local_height_addition_formula → bounded_by_special_index

def main_theorem_hypotheses_valuation_height_bounds_5_3 : Prop :=
  Tate_algorithm_minimality → valuation_bound_for_non_special_kappa_valuation_height_bounds_5_2 → invariant_under_variable_change_valuation_height_bounds_5_3 → bounded_by_kappa → bounded_by_special_index →
    conductor_bounds

def example_curve_concrete_values : Prop :=
  global_conductor (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11 ∧
    conductor_product (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

end valuation_height_bounds_4
