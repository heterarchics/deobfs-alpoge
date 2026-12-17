import Proofs.error_bound_lifted
import Proofs.diophantine_approximation_bounds
import Proofs.siegel_lemma_data_setup

namespace bounded_height_framework.power_of_two_bounds_2
def exponential_growth_bound_power_of_two_bounds (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.main_result_estimates.exponent_bound_function_definition n * 530)
end bounded_height_framework.power_of_two_bounds_2

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open E entropy_decomposition_determinant main_result_estimates

def diophantine_approximation_property_power_of_two_bounds : Prop := ∀ {A : adelic_structure} (d : entropy_structure A), d.good_curve_structure 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((multivariate_polynomial_homogeneous.threshold_M_n 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (exponent_bound_function_definition n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : multivariate_polynomial_homogeneous.siegel_lemma_data_multivariate_polynomial_homogeneous d n, multivariate_polynomial_homogeneous.structure_main_hypotheses_multivariate_polynomial_homogeneous S (exponent_bound_function_definition n) J t ∧
    multivariate_polynomial_homogeneous.growth_conditions n (exponent_bound_function_definition n) (exponent_bound_function_definition n * 530) S.degree_bound_formula_smooth_frame_approximation_height_bounds J t ∧ S.sizes = 𝔖
def threshold_existence_3 : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (exponent_bound_function_definition n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (exponent_bound_function_definition n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def hydra_growth_complexity_bounds : Prop := ∀ j : ℕ, 2 ≤ j → adelic_transcendence_setup.eval_with_offset (lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds) j ≤ diophantine_approximation_height_bounds.sub_fin_succ 2 (12 * j + 65)

def approximation_implies_combinatorial_existence_power_of_two_bounds_2 : Prop := diophantine_approximation_universal_bound → diophantine_approximation_property_power_of_two_bounds
def threshold_and_existence_imply_bound_property : Prop := threshold_existence_3 → diophantine_approximation_property_power_of_two_bounds → bound_function_property exponential_growth_bound_power_of_two_bounds
def size_depth_complexity_upper_bounds : Prop := adelic_transcendence_setup.size_exponential_bound → depth_bound_estimate → hydra_growth_complexity_bounds

theorem main_result_under_hypotheses_power_of_two_bounds (span : weighted_degree_support.auxiliary_vanishing_condition_B weighted_degree_support.bound_d_n_M) (exists_with_subfield_closure : unitary_approximation_setup error_bound_expression_power_of_two_bounds)
    (existence_of_smoothness_bounded_height_framework_2 : main_implication_five_arg) (loc : main_implication_final) (reindex_mvpoly : adelic_transcendence_setup.preserves_multisorted_complexity_diophantine_complexity_bounds) {L : ℕ → ℕ → ℕ} (rule : bound_function_property L) :
    adelic_transcendence_setup.multisorted_complexity_property witt_vector_submodule_bounds (lifted_function_power_of_two_bounds L) :=
  reindex_mvpoly _ (loc span _ (existence_of_smoothness_bounded_height_framework_2 exists_with_subfield_closure L rule))

section
variable (max_distance : ∀ j, 2 ≤ j → adelic_transcendence_setup.log_product_lower_bound_diophantine_complexity_bounds j (adelic_transcendence_setup.eval_with_offset (lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds) j)) (sub_fin_succ : hydra_growth_complexity_bounds)
include max_distance sub_fin_succ

theorem approximation_from_hypotheses_power_of_two_bounds (nat : adelic_transcendence_setup.diophantine_approximation_property_diophantine_complexity_bounds_2) (n : ℕ) : diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (sub_fin_succ _ (by omega)) (max_distance _ (by omega))

theorem log_bound_from_main_at_12_78 (h : adelic_transcendence_setup.main_implication_log_bound) : adelic_transcendence_setup.log_inequality_bound_diophantine_complexity_bounds (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, sub_fin_succ j hj, max_distance j hj⟩
end

end bounded_height_framework.power_of_two_bounds_2
