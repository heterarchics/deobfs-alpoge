import Proofs.continuous_lub_selection_2
import Proofs.base_case_lift_transfer
import Proofs.unit_coefficient_ideal
import Proofs.charpoly_minpoly_p_adic
import Proofs.prime_ideal_embedding
import Proofs.canonical_reduction_frobenius
import Proofs.uniform_measure_box_twist
import Proofs.sieve_decomposition
import Proofs.sieve_structured_set_2
import Proofs.minkowski_lattice_bound
import Proofs.height_upper_bound_conjecture
import Proofs.height_bound_conjecture
import Proofs.tower_exponent_height_bounds
import Proofs.tower_function_bounds
import Proofs.good_bound_existence
import Proofs.prime_ideal_decomposition
import Proofs.birational_bundle_instance

namespace bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
open entropy_decomposition_determinant

theorem number_field_approximation_bound_height_bound_conjectures_4 : paired_orthogonality.number_field_bound_prop := fun F _ _ T s m J hyp one left_kernel_of_one_minus_eps =>
  sieve_bilinear_intersection_axioms.main_estimates_and_descent.adelic_structure_main_theorem (frobenius_rank_preservation_exists (G.base_case_theorem_holds.elim opaque_nonempty_from_m))
      sieve_bilinear_intersection_axioms.main_estimates_and_descent.existence_of_good_bound_result
    entropy_admissibility.box_twist_condition_at_2000
    (prime_lift_factorization_implies_embedding unramified_embedding_separation_algebraic_number_theory_minkowski_3 main_result_28) good_basis_exists_instance main_existence_statement_instance
        (sieve_implies_structured_set_unconditional full_conditions_bundle.implies_sieve_decomposition_statement)
    sieve_bilinear_intersection_axioms.main_estimates_and_descent.full_closure_structure_instance_construction sieve_bilinear_intersection_axioms.main_estimates_and_descent.seq_elem F T s m J hyp one
        (by rwa [sieve_bilinear_intersection_axioms.main_estimates_and_descent.complexity_bound_formula_main_estimates_and_descent, add_comm])

theorem height_bound_via_discriminant : height_bound_conjecture_height_bound_conjectures_4 := fun t F _ _ x h₀ h₁ => by
  have := paired_orthogonality.inverse_factorial_superexponential_bound number_field_approximation_bound_height_bound_conjectures_4 t F x h₀ h₁
  rwa [paired_orthogonality.step_three, add_comm _ (normalized_log_discriminant_algebraic_number_theory_minkowski F)] at this

theorem on_quadratic_expression : computable_height_bound_for_all_degrees fun t => diophantine_approximation_height_bounds.dense_subring_structure_construction 2 (2 ^ 16 * (t + 2)) :=
  paired_orthogonality.slope_special_power_bound number_field_approximation_bound_height_bound_conjectures_4

theorem height_upper_bound_conjecture_height_bound_conjectures_4_3 : height_upper_bound_conjecture_height_bound_conjectures_4_2 := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : diophantine_approximation_height_bounds.dense_subring_structure_construction 2 (2 ^ 16 * (t + 2)) ≤ diophantine_approximation_height_bounds.dense_subring_structure_construction 3 (2 ^ 13 * (t + 2)) :=
    E.hydra_growth_complexity_bounds.tower_two_monotone 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ diophantine_approximation_height_bounds.dense_subring_structure_construction 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (paired_orthogonality.inverse_factorial_superexponential_bound number_field_approximation_bound_height_bound_conjectures_4 t F x h₀ h₁).trans (add_le_add le_rfl
    (((paired_orthogonality.error_bound_basic_properties _ F).2.1 _ _ C).trans ((paired_orthogonality.error_bound_basic_properties _ F).2.2.2.1 _ _ e)))
  rwa [paired_orthogonality.step_three, add_comm _ (normalized_log_discriminant_algebraic_number_theory_minkowski F)] at this

end bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
