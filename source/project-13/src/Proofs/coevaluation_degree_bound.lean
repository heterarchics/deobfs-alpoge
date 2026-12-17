import Proofs.sieve_embedding_construction

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)

def field_degree_log_bound (F : Type) [Field F] [NumberField F] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def scaled_approximation {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z)
    (s : A.computable_with_exp_bound) (Q : ℕ) : A.M.F :=
  C.E.ef ((s : A.F), (Q : A.F))

structure good_coevaluation_properties (A : masking_structure) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.computable_with_exp_bound) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.finite_step_range_condition (scaled_approximation C s Q) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (scaled_approximation C s Q) (k * R)
  power_param : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.computable_with_exp_bound) (y : A.M.F),
      A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.computable_with_exp_bound) ^ m) → 2 * house (s : A.F) ≤
        ((q : ℕ) : ℝ) ^ m →
    A.dual_weighted_def q ((A.prime_subgroup q).scale_selection y) (scaled_approximation C s (q ^ m)) ≤ ∑ v, A.dual_weighted_def q ((A.prime_subgroup q).scale_selection y) (z v) +
      m * Real.log (q : ℕ) * (norm_from_origin (scaled_approximation C s (q ^ m)).shift_by_neg_mean *
          (∑ v, norm_from_origin (z v).shift_by_neg_mean - norm_from_origin (scaled_approximation C s (q ^ m)).shift_by_neg_mean)) +
      (k + 1) * error_term_polynomial c k R H + (k * R : ℝ) ^ 2 * field_degree_log_bound A.F
  red : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z), ∃ (f : A.pair_type_of_A_F → ℝ) (g : Nat.Primes → ℝ), A.equiv_structure f g ∧
    is_admissible_log_weight g (2 * (k * R) * (∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms c k R H)) ∧
        ∀ (P : A.pair_type_of_A_F) (s : A.computable_with_exp_bound) (Q : ℕ) (σ : witt_vector_over_Zp P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : witt_vector_over_Zp P.1) → Q * σ = P.2 s →
          (∀ v, IsUnit (σ - (N v : witt_vector_over_Zp P.1))) →
      dist (A.fiber_map_x P (scaled_approximation C s Q))
        (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (z v)) (constant_term_to_one_point σ)) ^ 2 ≤
                                     4 * (k * R) * f P

def existence_of_good_bound_main_estimates_and_descent : Prop := ∀ (A₀ : adelic_structure) (d₀ : entropy_structure A₀) (F : Type) [Field F] [NumberField F],
    frobenius_map_preserves_rank A₀ →
  ∃ (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F) (dg : height_function_structure_algebraic_number_theory_minkowski d₀ B), good_coevaluation_properties ⟨F, A₀, d₀, B, dg⟩ 2000

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
