import Proofs.sieve_embedding_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function realizes_L exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple flow_update separates_points_by_algebra_maps)

def constant_log_degree_bound (F : Type) [Field F] [NumberField F] : ℝ := 100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def scaled_approximation {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.computable_with_exp_bound) (Q : ℕ) : A.M.F :=
  C.E.ef ((s : A.F), (Q : A.F))

structure auxiliary_structure_properties (A : masking_structure) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.computable_with_exp_bound) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.finite_step_range_condition (scaled_approximation C s Q) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (scaled_approximation C s Q) (k * R)
  modified_energy_functional : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.computable_with_exp_bound) (y : A.M.F), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.computable_with_exp_bound) ^ m) → 2 * house (s : A.F) ≤ ((q : ℕ) : ℝ) ^ m →
    A.dual_weighted_def q ((A.prime_subgroup q).nonunit_iff_has_zero y) (scaled_approximation C s (q ^ m)) ≤ ∑ v, A.dual_weighted_def q ((A.prime_subgroup q).nonunit_iff_has_zero y) (z v) +
      m * Real.log (q : ℕ) * (hermitian_norm (scaled_approximation C s (q ^ m)).shift_by_neg_mean * (∑ v, hermitian_norm (z v).shift_by_neg_mean - hermitian_norm (scaled_approximation C s (q ^ m)).shift_by_neg_mean)) +
      (k + 1) * error_term_polynomial c k R H + (k * R : ℝ) ^ 2 * constant_log_degree_bound A.F
  red : ∀ {k R H N z} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z), ∃ (f : A.homogeneous_prime_annihilator → ℝ) (g : Nat.Primes → ℝ), A.equiv_structure f g ∧
    is_admissible_log_weight g (2 * (k * R) * (∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms c k R H)) ∧ ∀ (P : A.homogeneous_prime_annihilator) (s : A.computable_with_exp_bound) (Q : ℕ) (σ : witt_vector_over_Zp P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : witt_vector_over_Zp P.1) → Q * σ = P.2 s → (∀ v, IsUnit (σ - (N v : witt_vector_over_Zp P.1))) →
      dist (A.fiber_map_x P (scaled_approximation C s Q))
        (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (z v)) (constant_term_to_one_point σ)) ^ 2 ≤ 4 * (k * R) * f P

def main_existence_proposition_main_estimates_and_descent : Prop := ∀ (A₀ : adelic_structure) (d₀ : entropy_structure A₀) (F : Type) [Field F] [NumberField F], frobenius_map_preserves_rank A₀ →
  ∃ (B : structure_tate_data A₀ F) (dg : degree_function_axioms d₀ B), auxiliary_structure_properties ⟨F, A₀, d₀, B, dg⟩ 2000

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
