import Proofs.diophantine_complexity_bounds_2
import Proofs.diophantine_growth_bounds

namespace bounded_height_framework_2.adelic_transcendence_setup
open E
def scaled_argument_function (b n k : ℕ) : ℕ := eventually_rat_approximation_pow4.base_growth_function n (2 * k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity b n (20 * k ^ 4))
def tower_exponent_fn (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def bounding_function_f (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (tower_exponent_fn a s n k) + 1) * tower_exponent_fn a s n k
def aux_func_b (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
def base_5ary_function : ℕ → ℕ → ℕ → ℕ → ℕ := aux_func_b (bounding_function_f scaled_argument_function)

def linear_index (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ linear_index j
def scaled_j (j : ℕ) : ℕ := 600 * j
def mem_and_inv_mem_implies_reduction_nonzero (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def composite_bound_a (j : ℕ) : ℕ := 10 * mem_and_inv_mem_implies_reduction_nonzero j * (2 * linear_index j + 5)
def composite_bound_b (j : ℕ) : ℕ := 2 * composite_bound_a j + 77 * mem_and_inv_mem_implies_reduction_nonzero j
def size (j : ℕ) : ℕ := auxiliary_degree_bound_diophantine_complexity_bounds (scaled_j j) (composite_bound_b j) (weighted_degree_support.bound_r_m_N 2 (depth j) (composite_bound_b j))
def eval_with_offset (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * scaled_j j + 5) 2 (depth j + 1) (size j) + 2
end bounded_height_framework_2.adelic_transcendence_setup

noncomputable section
namespace bounded_height_framework_2.adelic_transcendence_setup
open E entropy_decomposition_determinant

def single_type_ramsey_bound (F : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : problem_data) (b : ℕ), T.problem_valid → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι * T.n ≤ b → prime_extraction_property_approximation_framework T (F b T.n T.k) (F b T.n T.k)
def multi_type_ramsey_bound (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def main_implication_five_arg : Prop := eventually_rat_approximation_pow4.finite_set_extension_to_large_set → single_type_ramsey_bound scaled_argument_function
def main_implication_final : Prop := weighted_degree_support.auxiliary_vanishing_condition_B weighted_degree_support.bound_d_n_M → ∀ F, single_type_ramsey_bound F → multi_type_ramsey_bound multivariate_polynomial_vanishing_approximation_framework (bounding_function_f F)
def preserves_multisorted_complexity_diophantine_complexity_bounds : Prop := ∀ F, multi_type_ramsey_bound multivariate_polynomial_vanishing_approximation_framework F → multi_type_ramsey_bound extended_hypotheses_spectral_sl2_analytic_3 (aux_func_b F)

def logarithmic_bound_predicate : Prop := ∀ h t : ℕ, 1000 ≤ t →
  witt_vector_weighted_frobenius.parameter_constraints_main_result_estimates 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def conjunction_of_bounds : Prop := ∀ j : ℕ, 2 ≤ j → exp_dominance_condition j (scaled_j j) (depth j) (composite_bound_a j) (composite_bound_b j) ∧ 1000 ≤ mem_and_inv_mem_implies_reduction_nonzero j ∧
  3 * scaled_j j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def main_hypothesis_bundle_implication_diophantine_complexity_bounds : Prop := logarithmic_bound_predicate → conjunction_of_bounds → main_conjecture_statement_diophantine_complexity_bounds → main_implication_statement_diophantine_complexity_bounds →
  ∀ B, multi_type_ramsey_bound extended_hypotheses_spectral_sl2_analytic_3 B → ∀ j, 2 ≤ j → log_product_lower_bound_diophantine_complexity_bounds j (eval_with_offset B j)
def size_exponential_bound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def hydra_growth_complexity_bounds : Prop := ∀ j : ℕ, 2 ≤ j → eval_with_offset base_5ary_function j ≤ diophantine_approximation_height_bounds.is_scalar_tower_map 2 (36 * j + 107)
def size_depth_complexity_upper_bounds : Prop := size_exponential_bound → hydra_growth_complexity_bounds
def diophantine_approximation_implication : Prop := ∀ n B x : ℕ, B ≤ diophantine_approximation_height_bounds.is_scalar_tower_map 2 x → log_product_lower_bound_diophantine_complexity_bounds (n + 2) B →
  diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.is_scalar_tower_map 3 (x + 1) : ℕ)
def log_inequality_bound_diophantine_complexity_bounds (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def main_implication_log_bound : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ diophantine_approximation_height_bounds.is_scalar_tower_map 2 (A * j + C), log_product_lower_bound_diophantine_complexity_bounds j B) →
  log_inequality_bound_diophantine_complexity_bounds A (A + C + 1 : ℕ)

section
variable (span : weighted_degree_support.auxiliary_vanishing_condition_B weighted_degree_support.bound_d_n_M) (elim : weighted_degree_support.NullstellensatzCertificate)
  (aux : witt_vector_weighted_frobenius.substitution_coefficient_estimates) (level : eventually_rat_approximation_pow4.finite_set_extension_to_large_set) (existence_of_smoothness_bounded_height_framework_2 : main_implication_five_arg) (loc : main_implication_final)
  (scaled_polynomial : preserves_multisorted_complexity_diophantine_complexity_bounds) (lemma_nat_inequality : logarithmic_bound_predicate) (par : conjunction_of_bounds) (cert : hermitian_matrix_identities) (compatible_valuation_unique_eventually : algebra_map_valuation_compatibility_diophantine_complexity_bounds)
  (embed_vertex_or_node_into_augmented : three_variable_algebra_map_existence) (max_nat_degree : evaluation_valuation_bounds) (index_to_variable : algebra_map_existence_to_valuation_bounds_implication) (first : valuation_set_filtration_properties)
  (second : valuation_compatibility_to_polynomial_membership_implication) (sort : smooth_factorization_bound) (from_good : valuation_divisibility_condition_diophantine_complexity_bounds) (triple : ideal_factorization_to_main_construction_implication) (h_val_div_imp : valuation_divisibility_to_main_implication)
  (nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz : main_hypothesis_bundle_implication_diophantine_complexity_bounds)
include span elim aux level existence_of_smoothness_bounded_height_framework_2 loc scaled_polynomial lemma_nat_inequality par cert compatible_valuation_unique_eventually embed_vertex_or_node_into_augmented max_nat_degree index_to_variable first second sort from_good triple h_val_div_imp nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz

theorem predicate_holds_at_computed_bound (j : ℕ) (hj : 2 ≤ j) : log_product_lower_bound_diophantine_complexity_bounds j (eval_with_offset base_5ary_function j) :=
  nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz lemma_nat_inequality par (cert aux elim) (h_val_div_imp from_good (triple sort) (second compatible_valuation_unique_eventually (first compatible_valuation_unique_eventually (index_to_variable embed_vertex_or_node_into_augmented max_nat_degree)))) _
    (scaled_polynomial _ (loc span _ (existence_of_smoothness_bounded_height_framework_2 level))) j hj
end

theorem approximation_from_hypotheses_power_of_two_bounds (nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz : ∀ j, 2 ≤ j → log_product_lower_bound_diophantine_complexity_bounds j (eval_with_offset base_5ary_function j)) (is_scalar_tower_map : hydra_growth_complexity_bounds) (nat : diophantine_approximation_implication)
    (n : ℕ) : diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (diophantine_approximation_height_bounds.is_scalar_tower_map 3 (36 * n + 180) : ℕ) :=
  nat n _ (36 * (n + 2) + 107) (is_scalar_tower_map _ (by omega)) (nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz _ (by omega))

theorem log_bound_from_main_at_12_78 (nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz : ∀ j, 2 ≤ j → log_product_lower_bound_diophantine_complexity_bounds j (eval_with_offset base_5ary_function j)) (is_scalar_tower_map : hydra_growth_complexity_bounds)
    (h : main_implication_log_bound) : log_inequality_bound_diophantine_complexity_bounds (36 : ℕ) (144 : ℕ) :=
  h 36 107 (by norm_num) fun j hj => ⟨_, is_scalar_tower_map j hj, nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz j hj⟩

end bounded_height_framework_2.adelic_transcendence_setup
