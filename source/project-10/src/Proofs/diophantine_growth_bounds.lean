import Proofs.ramsey_density_complexity
import Proofs.lattice_approx_construction_2
import Proofs.homogeneous_vanishing_bounds

namespace bounded_height_framework.eventually_rat_approximation_pow4
open E height_bound_monomial_system weighted_degree_support
def base_growth_function (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * lattice_approximation_construction.def_lattice_approximation_construction_4 n)
def scaled_argument_function (a k : ℕ) : ℕ := base_growth_function a (2 * k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * k ^ 4))
def tower_exponent_fn (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
def bounding_function_f (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (tower_exponent_fn a k) + 1) * tower_exponent_fn a k
def base_5ary_function : ℕ → ℕ → ℕ := tower_data_probabilistic_independence_bounds.aux_func_b (bounding_function_f scaled_argument_function)
def size (d t : ℕ) : ℕ := combined_degree_bound_bounded_height_framework (auxiliary_bound_computation witt_approximation_core.Q_times_opaque_zero_le_J witt_approximation_core.specialized_power_bound bound_l d t)
def complexity_bound_with_B (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  linear_factor_bound_expression_positivity F.extended_degree_bound d t (B (tower_data_probabilistic_independence_bounds.degree_threshold_bound d t) (size d t)) ((B (tower_data_probabilistic_independence_bounds.degree_threshold_bound d t) (size d t) + 1) * size d t)
end bounded_height_framework.eventually_rat_approximation_pow4

noncomputable section
namespace bounded_height_framework.eventually_rat_approximation_pow4
open E height_bound_monomial_system entropy_decomposition_determinant tower_data_probabilistic_independence_bounds weighted_degree_support E.lattice_approximation_construction

def main_existence_statement_growth_bounds_diophantine : Prop := ∀ {A : adelic_structure} (d : entropy_structure A), d.good_curve_structure 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ def_lattice_approximation_construction_4 n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) →
  100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : chain_threshold_structure d n, large_params_struct S (def_lattice_approximation_construction_2 n) J t ∧
    growth_param_conditions n (def_lattice_approximation_construction_2 n) (def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n) S.c₀ J t ∧ S.sizes = 𝔖
def graph_property_transfer_growth_bounds_diophantine : Prop := main_hypothesis_statement_lattice_approximation_construction → main_existence_statement_growth_bounds_diophantine
def main_implication_five_arg : Prop := main_existence_statement_growth_bounds_diophantine → single_type_ramsey_bound scaled_argument_function
def main_implication_final : Prop := auxiliary_vanishing_condition_B bound_d_n_M → ∀ F, single_type_ramsey_bound F → multi_type_ramsey_bound multivariate_polynomial_vanishing_approximation_framework (eventually_rat_approximation_pow4.bounding_function_f F)
def implication_prop_d : Prop := monic_polynomial_factorization_bound witt_approximation_core.Q_times_opaque_zero_le_J witt_approximation_core.specialized_power_bound bound_l → ∀ B, multi_type_ramsey_bound witt_vector_submodule_bounds B →
  ∀ d t : ℕ, diophantine_approximation_height_bounds.extended_graph_type d (1 / (t + 1)) (eventually_rat_approximation_pow4.complexity_bound_with_B B d t)
def hydra_growth_complexity_bounds : Prop := ∀ d t : ℕ, eventually_rat_approximation_pow4.complexity_bound_with_B eventually_rat_approximation_pow4.base_5ary_function d t < diophantine_approximation_height_bounds.sub_fin_succ 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2) - 1)
def diophantine_approximation_prop_growth_bounds_diophantine : Prop := ∀ n A x : ℕ, A < diophantine_approximation_height_bounds.sub_fin_succ 2 x → diophantine_approximation_height_bounds.extended_graph_type 1 (1 / (n + 1)) A →
  diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 3 (x + 1) : ℕ)

theorem main_theorem_growth_bounds_diophantine (hS : auxiliary_vanishing_condition_B bound_d_n_M) (hC : monic_polynomial_factorization_bound witt_approximation_core.Q_times_opaque_zero_le_J witt_approximation_core.specialized_power_bound bound_l) (hL : main_hypothesis_statement_lattice_approximation_construction)
    (h₀ : graph_property_transfer_growth_bounds_diophantine) (h₁ : eventually_rat_approximation_pow4.main_implication_five_arg) (h₂ : eventually_rat_approximation_pow4.main_implication_final) (h₃ : preserves_multisorted_complexity_diophantine_complexity_bounds) (h₄ : eventually_rat_approximation_pow4.implication_prop_d) (h₅ : eventually_rat_approximation_pow4.hydra_growth_complexity_bounds)
    (h₆ : eventually_rat_approximation_pow4.diophantine_approximation_prop_growth_bounds_diophantine) (n : ℕ) :
    diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.sub_fin_succ 3 (5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1) : ℕ) :=
  h₆ n _ _ (h₅ 1 n) (h₄ hC _ (h₃ _ (h₂ hS _ (h₁ (h₀ hL)))) 1 n)

end bounded_height_framework.eventually_rat_approximation_pow4
