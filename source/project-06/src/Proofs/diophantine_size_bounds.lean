import Proofs.diophantine_approx_bound_5
import Proofs.transcendence_degree_bounds_2

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_3
open diophantine_approximation_height_bounds AlgebraicGeometry NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.distance_completeness
open bounded_height_framework.distance_completeness.geometric_height_bound_statements bounded_height_framework.transcendence_degree_height_bounds smooth_proper_scheme_over_field Real

def step_three (g : ℕ) : ℕ := 10 ^ 10 * (g + 2) ^ 2
def size_bound_g (g : ℕ) : ℕ := size (step_three g + threshold_power (g + 1) 2)
def log_adjusted_bound (g n : ℕ) : ℕ := size_bound_g g + (Nat.log 2 (n + 1) + 1)
def objective_function (g : ℕ) : ℕ := 2 ^ (size_bound_g g + 1)
def prime_factor_bound_diophantine_height_bounds_5 (g : ℕ) : ℕ+ := lift_scale_factor 1 (size (g + 1 + threshold_power (g + 1) 5))
def composite_bound_g_diophantine_height_bounds_5 (g : ℕ) : ℕ+ := lift_scale_factor (prime_factor_bound_diophantine_height_bounds_5 g) (size (objective_function g + threshold_power (objective_function g) 4)) *
  (prime_factor_bound_diophantine_height_bounds_5 g ^ (g + 1) * lift_scale_factor (prime_factor_bound_diophantine_height_bounds_5 g) (size (objective_function g + threshold_power (objective_function g) 5))) *
    lift_scale_factor (prime_factor_bound_diophantine_height_bounds_5 g) (size (g + 1 + threshold_power (g + 1) 5))
def auxiliary_bound_function (g n : ℕ) : ℕ := sub_fin_succ 3 (10 ^ 15 * (nested_power_index (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] g (log_adjusted_bound g n) + 1) ^ 5)

def valuation_membership_condition_diophantine_height_bounds_5 {K : Type} [Field K] [CharZero K] {n s r : ℕ} (D : Fin n → Derivation ℚ K K) (Φ : Set K)
    (t : Fin s → K) (φ κ : K) (c : ℚ≥0) (h j : Fin r → K) : Prop :=
  (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 → ∀ O : ValuationSubring K, rationals_and_elements_in_valuation_subring O t → ∃ (u : Fin n → K) (i : Fin r),
    let b := (κ / (φ * j l)) ^ c.den * h i ^ c.num * wronskian_determinant_diophantine_approximation_framework_2_2 D u ^ c.den
    (∀ a, u a ∈ Φ) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 D u ∈ Φ ∧ b ∈ Φ ∧ 1 ≤ O.valuation b

def ideal_sheaf_valuation_property : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s)
  (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.divisor_data) (φ κ : V.K) (i : Fin (q + 1))
  (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin g → V.K), 𝒜.size_bound_class g → (∃ x, x ∈ (𝒜.U i).1) →
  (∀ a b, shift_deriv b (𝒜.τ a) = if a = b then 1 else 0) → K.good_kahler_form (φ • max_minors_matrix 𝒜.τ) → bounded_dependence_with_constant g 𝒜.τ φ →
  𝒜.divisor_condition_divisor_valuation_covering_data g K i κ → manin_condition_with_exponent Y c W → c.num + c.den ≤ g → generates_ideal_on_affine_open Y (𝒜.U i) h →
  generates_ideal_on_affine_open W (𝒜.U i) j → (∀ l, bounded_dependence_with_constant g 𝒜.τ (h l) ∧ bounded_dependence_with_constant g 𝒜.τ (j l)) →
    valuation_membership_condition_diophantine_height_bounds_5 shift_deriv {f | bounded_dependence_with_constant (size (step_three g)) 𝒜.τ f} (𝒜.t i) φ κ c h j

def germ_norm_bound_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s r : ℕ) (Φ : Set 𝒢.K)
  (t : Fin s → 𝒢.K) (φ κ : 𝒢.K) (c : ℚ≥0) (h j : Fin r → 𝒢.K) (w : theory_with_continuous_lub F) (N : ℕ+), 𝒢.valuation_compatibility_state_machine_expansion a 2 L 0 → Φ.Finite →
  s + Φ.ncard ≤ a → (∀ u ∈ Φ, 𝒢.constrained_simplex 2 L u) → (∀ i, t i ∈ Φ) → φ ∈ Φ → κ ∈ Φ → (∀ i, h i ∈ Φ ∧ j i ∈ Φ) →
  valuation_membership_condition_diophantine_height_bounds_5 𝒢.D Φ t φ κ c h j → (∀ i, w.norm (𝒢.z.val (t i)) ≤ w.bound N) →
    𝒢.germ_log_inequality Φ (lift_scale_factor N (size (L + threshold_power a 4))) w (-log (w.norm (𝒢.z.val κ / 𝒢.z.val φ)) +
      (-(c : ℝ) * log (⨆ i, w.norm (𝒢.z.val (h i))) + log (⨆ i, w.norm (𝒢.z.val (j i))) - w.local_height_weight))

def error_bound_compatibility_diophantine_height_bounds_5_2 : Prop := ∀ e err, germ_height_bound_main e err →
  diophantine_height_bounds_3.diophantine_approximation_bound_height_bound_roth_theorem (fun g n d => e g (log_adjusted_bound g n) d + size (objective_function g + threshold_power (objective_function g) 3))
    fun g n d L => err g (log_adjusted_bound g n) d L + d * (1 + 2 * log (composite_bound_g_diophantine_height_bounds_5 g : ℕ))

def auxiliary_inequality_chain : Prop := ∀ g n d, let c := size (objective_function g + threshold_power (objective_function g) 3) + 2 * Nat.log 2 (composite_bound_g_diophantine_height_bounds_5 g) + 4
  auxiliary_bound_function g n + c ≤ error_bound_a_j g n ∧ error_schedule_ab (g + d) (log_adjusted_bound g n) + (d + 1) * c ≤ error_bound_a_j (g + d) n ∧
    error_bound_a_j (g + d) g ≤ error_bound_g (g + d)

def monomial_degree_dependence : Prop := geometric_valuation_bound_statement → height_bound_valuation_framework.approximation_condition_weighted_triple_approximation → iterated_transcendence_bound →
  (∀ g, pair_valuation_transfer (g + 1) (function_growth_bounds (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1)]) → ideal_sheaf_valuation_property
def norm_ring_hom_bounds : Prop := product_formula_axiom → germ_closure_properties_height_bound_roth_theorem_2 → height_bound_roth_theorem.ghost_map_span_estimate → germ_norm_bound_property
def size_cost_growth_bounds : Prop := product_formula_axiom → derivations_existence_statement → germ_closure_properties_height_bound_roth_theorem_2 → point_to_germ_realization → derivation_basis_valuation_condition → germ_adjoin_propagation →
  transcendence_degree_height_bounds.finite_solution_bound → germ_matrix_norm_bound → height_bound_roth_theorem.germ_height_transfer → height_bound_roth_theorem.germ_sum_height_bound → ideal_sheaf_valuation_property → germ_norm_bound_property →
  error_bound_compatibility_diophantine_height_bounds_5_2
def tower_power_bounds : Prop := four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → auxiliary_inequality_chain
def complexity_bound_inequalities : Prop := auxiliary_inequality_chain →
  ((diophantine_height_bounds_3.diophantine_approximation_bound_height_bound_roth_theorem (fun g n d => error_schedule_ab (g + d) (log_adjusted_bound g n) + size (objective_function g + threshold_power (objective_function g) 3))
      fun g n d L => L + error_schedule_ab (g + d) (log_adjusted_bound g n) + d * (1 + 2 * log (composite_bound_g_diophantine_height_bounds_5 g : ℕ))) →
    diophantine_height_bounds_3.concrete_approximation_statement ∧ height_inequality_with_specific_error error_bound_g) ∧
  ((diophantine_height_bounds_3.diophantine_approximation_bound_height_bound_roth_theorem (fun g n _ => auxiliary_bound_function g n + size (objective_function g + threshold_power (objective_function g) 3)) fun g n d L =>
      auxiliary_bound_function g n * (d * (1 + log d) ^ auxiliary_bound_function g n + L) + d + d * (1 + 2 * log (composite_bound_g_diophantine_height_bounds_5 g : ℕ))) →
    diophantine_approximation_height_bound_expression)
def main_number_theoretic_result : Prop := product_formula_axiom → distance_completeness.variety_covering_property → ampleness_implies_effective_property → derivations_existence_statement → module_rank_equals_dimension →
  derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 → adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 → distance_completeness.log_bounded_on_divisor_complement → proper_closed_generic_point_regularity → ideal_sheaf_finite_support_statement →
  geometric_height_bound_statements.log_bounded_on_divisor_complement → ∀ G₀, simplified_dichotomy G₀ → diophantine_approximation_height_bound_expression → main_inequality_statement_diophantine_height_bounds_5
def power_tower_bounds : Prop := four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → ∀ g j, final_bound_with_factorial g j ≤ tower_degree_parameter g j

end bounded_height_framework.diophantine_height_bounds_3
