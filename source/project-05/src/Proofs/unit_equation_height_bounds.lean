module
public import Proofs.bounded_heights_computable
public import Proofs.schinzel_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Module Height

def discriminant_log_bound_property (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) →
      IntermediateField.adjoin ℚ S = ⊤ → Real.log |(discr F : ℝ)| ≤ C d * J

def height_lower_bound_property_valuation_height_bounds_5 (g : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → 1 / (g d : ℝ) ≤ ht x

def unit_equation_with_generators_property (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C d * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def unit_equation_property_valuation_height_bounds_5 (C : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C d * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def power_sum_unit_property (N : ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, N d ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def bound_d_plus_one_times_sum (B : ℕ → ℕ → ℕ) (d : ℕ) : ℕ :=
  (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1)

def sum_A_plus_C (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ e ∈ Finset.range (d + 1), (A e 0 + C e)

def bound_quadratic_in_sum (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) : ℕ :=
  2 * (5 + sum_A_plus_C A C d + sum_A_plus_C A C d * sum_A_plus_C A C d * d)

def bound_scaled_by_g (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) : ℕ :=
  bound_quadratic_in_sum A C d * g d + bound_quadratic_in_sum A C d + 1

def prop_of_bound : Prop := height_lower_bound_property_valuation_height_bounds_5 (bound_d_plus_one_times_sum height_count_bound_valuation_height_bounds_5)

def prop_of_conditions_valuation_height_bounds_5_2 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, extended_graph_type d (1 / (n + 1)) (A d n)) →
    discriminant_log_bound_property C →
      unit_equation_property_valuation_height_bounds_5 (bound_scaled_by_g A C (bound_d_plus_one_times_sum height_count_bound_valuation_height_bounds_5))

def prop_of_conditions_valuation_height_bounds_5_3 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), (∀ d n : ℕ, extended_graph_type d (1 / (n + 1)) (A d n)) →
    discriminant_log_bound_property C →
      power_sum_unit_property (bound_scaled_by_g A C (bound_d_plus_one_times_sum height_count_bound_valuation_height_bounds_5))

def prop_computability_of_bound : Prop :=
  Computable (bound_d_plus_one_times_sum height_count_bound_valuation_height_bounds_5) ∧
    ∀ (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Computable₂ A → Computable C →
      Computable (bound_scaled_by_g A C (bound_d_plus_one_times_sum height_count_bound_valuation_height_bounds_5))

def prop_of_valuation_height_bounds_5_2 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, bounded_heights_property B → height_lower_bound_property_valuation_height_bounds_5 (bound_d_plus_one_times_sum B)

def prop_of_conditions_valuation_height_bounds_5_4 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ), (∀ d, 0 < g d) → height_bound_via_valuations_valuation_height_bounds_5_3 →
    discriminant_log_bound_property C → height_lower_bound_property_valuation_height_bounds_5 g → (∀ d n : ℕ, extended_graph_type d (1 / (n + 1)) (A d n)) →
      unit_equation_with_generators_property (bound_scaled_by_g A C g)

def prop_of_valuation_height_bounds_5_3 : Prop :=
  ∀ C : ℕ → ℕ, height_invariant_under_field_extension_valuation_height_bounds_5_3 → unit_equation_with_generators_property C → unit_equation_property_valuation_height_bounds_5 C

def prop_of_valuation_height_bounds_5_4 : Prop :=
  ∀ C : ℕ → ℕ, unit_equation_with_generators_property C → power_sum_unit_property C

end valuation_height_bounds_4
