import Proofs.continuous_lub_selection_2
import Proofs.bounded_presentation_base
import Proofs.unramified_embedding_sep
import Proofs.prime_lift_factorization
import Proofs.prime_lift_embedding
import Proofs.canonical_frobenius_reduction
import Proofs.uniform_measure_box_twist
import Proofs.witt_vector_covering_system
import Proofs.covering_system_sieving
import Proofs.house_embedding_norm
import Proofs.height_upper_bound_conjecture
import Proofs.height_bound_conjecture_5
import Proofs.iterated_tower
import Proofs.extension_existence_constant
import Proofs.minkowski_instance
import Proofs.birational_geometry_bundle

namespace bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
open entropy_decomposition_determinant height_bound_framework

theorem result_as_height_bound_results_restated_2 : paired_orthogonality.bounded_estimate_prop := fun F _ _ T s m J hyp one left_kernel_of_one_minus_eps =>
  sieve_bilinear_intersection_axioms.main_estimates_and_descent.main_existence_with_arithmetic_and_extension_data (exists_frobenius_map_preserves_rank_algebraic_number_theory_minkowski_3 (G.base_case_theorem_holds.elim opaque_nonempty_from_m)) sieve_bilinear_intersection_axioms.main_estimates_and_descent.main_existence_with_constant_2000
    entropy_admissibility.box_twist_condition_at_2000
    (prime_lift_factorization_implies_embedding unramified_embedding_separation_algebraic_number_theory_minkowski_3 main_result_58) good_basis_exists_for_number_field main_existence_statement_instance (covering_system_implies_sieving_existence full_conditions_bundle.covering_system_property_witt_vector_fundamentals)
    sieve_bilinear_intersection_axioms.main_estimates_and_descent.full_closure_structure_instance_construction sieve_bilinear_intersection_axioms.main_estimates_and_descent.seq_elem F T s m J hyp one (by rwa [sieve_bilinear_intersection_axioms.main_estimates_and_descent.number_field_complexity_bound, add_comm])

theorem result_as_height_bound_results_restated_3 : height_bound_conjecture_height_bound_conjectures_4 := fun t F _ _ x h₀ h₁ => by
  have := paired_orthogonality.inverse_factorial_superexponential_bound result_as_height_bound_results_restated_2 t F x h₀ h₁
  rwa [paired_orthogonality.step_three, add_comm _ (normalized_log_discriminant_algebraic_number_theory_minkowski F)] at this

theorem polynomial_growth_bound_height_bound_conjectures_4 : computable_height_bound_for_all_degrees fun t => diophantine_approximation_height_bounds.sub_fin_succ 2 (2 ^ 16 * (t + 2)) := paired_orthogonality.of_power_bound result_as_height_bound_results_restated_2

theorem height_upper_bound_conjecture_instance : height_upper_bound_conjecture_height_bound_conjectures_4_2 := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : diophantine_approximation_height_bounds.sub_fin_succ 2 (2 ^ 16 * (t + 2)) ≤ diophantine_approximation_height_bounds.sub_fin_succ 3 (2 ^ 13 * (t + 2)) :=
    E.hydra_growth_complexity_bounds.f_h_monotone 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ diophantine_approximation_height_bounds.sub_fin_succ 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (paired_orthogonality.inverse_factorial_superexponential_bound result_as_height_bound_results_restated_2 t F x h₀ h₁).trans (add_le_add le_rfl
    (((paired_orthogonality.error_term_basic_properties _ F).2.1 _ _ C).trans ((paired_orthogonality.error_term_basic_properties _ F).2.2.2.1 _ _ e)))
  rwa [paired_orthogonality.step_three, add_comm _ (normalized_log_discriminant_algebraic_number_theory_minkowski F)] at this

theorem main_approximation_result_tower_exponent_height_bounds {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    paired_orthogonality.diophantine_approximation_bound_algebraic_number_theory_minkowski q (1 / (t + 1)) (paired_orthogonality.tower_exponent_bound_main_estimates_and_descent (paired_orthogonality.aux_threshold q t)) (paired_orthogonality.aux_composite_bound q t) :=
  paired_orthogonality.degree_q_exists result_as_height_bound_results_restated_2 hq t

theorem nonzero_reduction_uniform_bound_implies_tower_double_exponential : nonzero_reduction_uniform_bound tower_double_exponential_height_bound_conjectures_4 := nonzero_reduction_uniform_bound_lemma result_as_height_bound_results_restated_2

theorem uniform_height_bound_exists_implies_iterated_tower : uniform_height_bound_exists_algebraic_number_theory_minkowski iterated_tower_height_bound_conjectures_4 := uniform_height_bound_exists_lemma result_as_height_bound_results_restated_2

theorem bivariate_root_height_bound_implies_iterated_tower_single : bivariate_root_height_bound iterated_tower_single := bivariate_root_height_bound_applied_to_iterated_tower result_as_height_bound_results_restated_2

theorem all_height_bounds_conjunction_ackermann : approximation_teichmuller.equal_sums_powers_main.all_height_bounds_conjunction_parametrized_height_bounds_3 fun g => ack 12 (g + 5) := ackermann_twelve_plus_five_height_bound_conjunction result_as_height_bound_results_restated_2

theorem bounded_error_with_log_growth_instance : bounded_error_with_log_growth_algebraic_number_theory_minkowski := bounded_error_with_log_growth_height_bound_conjectures_4 result_as_height_bound_results_restated_2

end bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
