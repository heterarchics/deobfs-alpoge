import Proofs.sieve_embedding_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple flow_update good_element_structure_valuation_integral_closure_convergence)

def constant_log_degree_bound (F : Type) [Field F] [NumberField F] : ℝ := 100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def of_mem_x {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (Q : ℕ) : A.M.F :=
  C.E.box_sum_over_finite_set ((s : A.F), (Q : A.F))

structure auxiliary_structure_properties (A : masking_structure) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.finite_step_range_condition (of_mem_x C s Q) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (of_mem_x C s Q) (k * R)
  power_param : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (y : A.M.F), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ^ m) → 2 * house (s : A.F) ≤ ((q : ℕ) : ℝ) ^ m →
    A.dual_weighted_def q ((A.filter_add_step q).nonunit_iff_valuation_lt_one y) (of_mem_x C s (q ^ m)) ≤ ∑ v, A.dual_weighted_def q ((A.filter_add_step q).nonunit_iff_valuation_lt_one y) (z v) +
      m * Real.log (q : ℕ) * (p_adic_norm_formula (of_mem_x C s (q ^ m)).is_rat_of * (∑ v, p_adic_norm_formula (z v).is_rat_of - p_adic_norm_formula (of_mem_x C s (q ^ m)).is_rat_of)) +
      (k + 1) * error_term_polynomial c k R H + (k * R : ℝ) ^ 2 * constant_log_degree_bound A.F
  red : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z), ∃ (f : A.e7_structure → ℝ) (g : Nat.Primes → ℝ), A.morphism_structure f g ∧
    is_admissible_log_weight g (2 * (k * R) * (∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms c k R H)) ∧ ∀ (P : A.e7_structure) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (Q : ℕ) (σ : witt_vector_over_Zp P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : witt_vector_over_Zp P.1) → Q * σ = P.2 s → (∀ v, IsUnit (σ - (N v : witt_vector_over_Zp P.1))) →
      dist (A.field_map P (of_mem_x C s Q))
        (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.field_map P (z v)) (constant_term_to_one_point σ)) ^ 2 ≤ 4 * (k * R) * f P

def main_existence_proposition_main_estimates_and_descent : Prop := ∀ (A₀ : matroid_structure_entropy_decomposition_determinant_3) (d₀ : entropy_structure A₀) (F : Type) [Field F] [NumberField F], frobenius_compatible A₀ →
  ∃ (B : structure_tate_data A₀ F) (dg : degree_function_axioms d₀ B), auxiliary_structure_properties ⟨F, A₀, d₀, B, dg⟩ 2000

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
