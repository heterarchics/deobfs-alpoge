import Proofs.power_of_two_error_bounds
import Proofs.diophantine_approximation_estimates

namespace bounded_height_framework_2.power_of_two_bounds_2
def exponential_growth_bound_power_of_two_bounds (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530)
end bounded_height_framework_2.power_of_two_bounds_2

noncomputable section
namespace bounded_height_framework_2.power_of_two_bounds_2
open E entropy_decomposition_determinant main_result_estimates

def main_combinatorial_existence_power_of_two_bounds : Prop := ∀ {A : adelic_structure} (d : entropy_structure A), d.good_curve_structure 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : chain_threshold_structure d n, automorphic_data_axioms S (exponent_bound_formula_main_result_estimates n) J t ∧
    growth_param_conditions n (exponent_bound_formula_main_result_estimates n) (exponent_bound_formula_main_result_estimates n * 530) S.c₀ J t ∧ S.sizes = 𝔖
def threshold_existence_3 : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def hydra_growth_complexity_bounds : Prop := ∀ j : ℕ, 2 ≤ j → adelic_transcendence_setup.eval_with_offset (base_5ary_function exponential_growth_bound_power_of_two_bounds) j ≤ diophantine_approximation_height_bounds.is_scalar_tower_map 2 (12 * j + 65)

def approximation_implies_combinatorial_existence_power_of_two_bounds_2 : Prop := main_approximation_hypothesis_main_result_estimates_2 → main_combinatorial_existence_power_of_two_bounds
def threshold_and_existence_imply_bound_property : Prop := threshold_existence_3 → main_combinatorial_existence_power_of_two_bounds → bound_function_property exponential_growth_bound_power_of_two_bounds
def size_depth_complexity_upper_bounds : Prop := adelic_transcendence_setup.size_exponential_bound → depth_bound_estimate → hydra_growth_complexity_bounds

theorem main_result_under_hypotheses_power_of_two_bounds (span : weighted_degree_support.auxiliary_vanishing_condition_B weighted_degree_support.bound_d_n_M) (proportional_iff_index_equivalence : unitary_approximation_setup error_bound_expression_power_of_two_bounds)
    (existence_of_smoothness_bounded_height_framework_2 : main_implication_five_arg) (loc : main_implication_final) (scaled_polynomial : adelic_transcendence_setup.preserves_multisorted_complexity_diophantine_complexity_bounds) {L : ℕ → ℕ → ℕ} (rule : bound_function_property L) :
    adelic_transcendence_setup.multi_type_ramsey_bound extended_hypotheses_spectral_sl2_analytic_3 (base_5ary_function L) :=
  scaled_polynomial _ (loc span _ (existence_of_smoothness_bounded_height_framework_2 proportional_iff_index_equivalence L rule))

section
variable (nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz : ∀ j, 2 ≤ j → adelic_transcendence_setup.log_product_lower_bound_diophantine_complexity_bounds j (adelic_transcendence_setup.eval_with_offset (base_5ary_function exponential_growth_bound_power_of_two_bounds) j)) (is_scalar_tower_map : hydra_growth_complexity_bounds)
include nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz is_scalar_tower_map

theorem approximation_from_hypotheses_power_of_two_bounds (nat : adelic_transcendence_setup.diophantine_approximation_implication) (n : ℕ) : diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.is_scalar_tower_map 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (is_scalar_tower_map _ (by omega)) (nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz _ (by omega))

theorem log_bound_from_main_at_12_78 (h : adelic_transcendence_setup.main_implication_log_bound) : adelic_transcendence_setup.log_inequality_bound_diophantine_complexity_bounds (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, is_scalar_tower_map j hj, nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz j hj⟩
end

end bounded_height_framework_2.power_of_two_bounds_2
