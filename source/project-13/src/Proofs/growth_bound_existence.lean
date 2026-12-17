import Proofs.error_bound_lifted
import Proofs.main_result_estimates

namespace bounded_height_framework.power_of_two_bounds_2
def growth_bound_natural_number_function (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.main_result_estimates.exponent_bound_formula_main_result_estimates
    n * 530)
end bounded_height_framework.power_of_two_bounds_2

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open E entropy_decomposition_determinant main_result_estimates

def main_existence_property_power_of_two_bounds : Prop := ∀ {A : adelic_structure} (d : entropy_structure A), d.good_curve_structure 2000 →
    ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J →
      5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : chain_threshold_structure d n,
      large_params_struct S (exponent_bound_formula_main_result_estimates n) J t ∧
    growth_param_conditions n (exponent_bound_formula_main_result_estimates n) (exponent_bound_formula_main_result_estimates n * 530) S.c₀ J t ∧ S.sizes = 𝔖
def intermediate_value_property : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q →
    (Q * 3 ^ (100 * n ^ 2)) ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def hydra_growth_complexity_bounds : Prop := ∀ j : ℕ, 2 ≤ j → adelic_transcendence_setup.auxiliary_bound_B_diophantine_complexity_bounds (lifted_function_power_of_two_bounds growth_bound_natural_number_function) j ≤
    diophantine_approximation_height_bounds.dense_subring_structure_construction 2 (12 * j + 65)

def approximation_implies_combinatorial_existence_power_of_two_bounds_2 : Prop := bounded_search_prop → main_existence_property_power_of_two_bounds
def threshold_and_existence_imply_bound_property : Prop := intermediate_value_property → main_existence_property_power_of_two_bounds → bound_function_property growth_bound_natural_number_function
def size_depth_complexity_upper_bounds : Prop := adelic_transcendence_setup.size_exponential_bound → depth_bound_estimate → hydra_growth_complexity_bounds

theorem span_rule_implies_property (span : weighted_degree_support.generalized_unique_polynomial weighted_degree_support.bound_d_n_M)
    (exists_with_subfield_closure : unitary_approximation_setup error_bound_expression_power_of_two_bounds)
    (existence_of_smoothness_bounded_height_framework_2 : main_implication_five_arg) (loc : main_implication_final) (of_level_set_bound : adelic_transcendence_setup.preserves_multisorted_complexity_diophantine_complexity_bounds) {L : ℕ → ℕ → ℕ}
    (rule : bound_function_property L) :
    adelic_transcendence_setup.uniform_finiteness_property witt_vector_submodule_bounds (lifted_function_power_of_two_bounds L) :=
  of_level_set_bound _ (loc span _ (existence_of_smoothness_bounded_height_framework_2 exists_with_subfield_closure L rule))

section
variable (max_distance : ∀ j, 2 ≤ j → adelic_transcendence_setup.coprime_log_inequality_property j (adelic_transcendence_setup.auxiliary_bound_B_diophantine_complexity_bounds (lifted_function_power_of_two_bounds growth_bound_natural_number_function) j))
  (dense_subring_structure_construction : hydra_growth_complexity_bounds)
include max_distance dense_subring_structure_construction

theorem reciprocal_bound_nat (nat : adelic_transcendence_setup.diophantine_approximation_property_diophantine_complexity_bounds_2) (n : ℕ) :
    diophantine_approximation_height_bounds.abc_conjecture_variant (1 / (n + 1)) (diophantine_approximation_height_bounds.dense_subring_structure_construction 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (dense_subring_structure_construction _ (by omega)) (max_distance _ (by omega))

theorem log_bound_from_main_at_12_78 (h : adelic_transcendence_setup.ramsey_type_statement) : adelic_transcendence_setup.log_inequality_bound_diophantine_complexity_bounds (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, dense_subring_structure_construction j hj, max_distance j hj⟩
end

end bounded_height_framework.power_of_two_bounds_2
